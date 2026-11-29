"""Recompile this project's Lean sources with pinned mathlib oleans."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from itertools import groupby
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
MATHLIB_REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def printed_axioms(log):
    audits = {name: [] for name in re.findall(r"'([^']+)' does not depend on any axioms", log)}
    for name, group in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        audits[name] = [value.strip() for value in group.split(",") if value.strip()]
    return audits


def paper_check(lean, env, out):
    path = ROOT / "checks" / "PaperTheorem.lean"
    result = subprocess.run([str(lean), str(path.name)], cwd=path.parent, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = result.stdout.decode("utf-8", errors="replace")
    if result.returncode == 0:
        audited_source = path.read_text("utf-8") + "\n#print axioms verifiedPaperTheorem\n"
        result = subprocess.run([str(lean), "--stdin"], cwd=path.parent, env=env,
                                input=audited_source.encode("utf-8"),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log += result.stdout.decode("utf-8", errors="replace")
    (out / "logs" / "PaperTheorem.txt").write_text(log, "utf-8")
    audits = printed_axioms(log)
    name = "verifiedPaperTheorem"
    passed = (result.returncode == 0 and name in audits
              and not (set(audits[name]) - STANDARD_AXIOMS)
              and "sorryAx" not in log and "uses 'sorry'" not in log)
    status = "verified" if passed else "check_failed"
    goals = re.findall(r"^⊢ (.+?)\s*$", log, re.M)
    if (result.returncode != 0 and log.count("error:") == 1
            and "error: unsolved goals" in log and goals == ["ADMath.RayGlobalReduction.ProjectiveEstimate"]):
        status = "open_proof_obligation"
    print(f"PaperTheorem   exit {result.returncode}   {status}", flush=True)
    return {"target": "ADMath.PaperTheorem", "file": path.relative_to(ROOT).as_posix(),
            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "exit_code": result.returncode, "status": status, "open_goals": goals, "verified": passed}


def library_axioms(lean, env, out, module_names):
    path = ROOT / "checks" / "LibraryAxioms.lean"
    result = subprocess.run([str(lean), path.name], cwd=path.parent, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = result.stdout.decode("utf-8", errors="replace")
    (out / "logs" / "LibraryAxioms.txt").write_text(log, "utf-8")
    count = re.search(r"Checked (\d+) theorem declarations", log)
    covered = re.search(r"Imported project modules with declarations: \[([^\]]*)\]", log)
    axioms = re.search(r"Axiom union: \[([^\]]*)\]", log)
    if result.returncode or not (count and covered and axioms):
        raise SystemExit(log)
    names = {n.strip() for n in covered.group(1).split(",")}
    missing = set(module_names) - names - {"ADMath", "ArvesonDouglas"}
    if missing:
        raise SystemExit(f"Missing from library audit imports: {sorted(missing)}")
    print(f"LibraryAxioms   exit 0   {count[1]} theorem declarations", flush=True)
    return {"file": path.relative_to(ROOT).as_posix(), "exit_code": 0,
            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "theorem_declaration_count": int(count[1]),
            "axiom_union": sorted(n.strip() for n in axioms.group(1).split(","))}


def build_order(files):
    ordered = []
    visiting = set()

    def visit(name):
        if name in ordered:
            return
        if name in visiting:
            raise ValueError(f"Import cycle at {name}")
        visiting.add(name)
        for dep in re.findall(r"^import\s+([\w.]+)", files[name].read_text("utf-8"), re.M):
            if dep in files:
                visit(dep)
        visiting.remove(name)
        ordered.append(name)

    for name in sorted(files):
        visit(name)
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=shutil.which("lean"))
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / "build")
    parser.add_argument("--module", action="append", help="Check just the named module using already built project imports.")
    parser.add_argument("--jobs", type=int, default=1, help="Number of independent modules to compile concurrently.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--require-paper", action="store_true",
                      help="Require a closed kernel proof of the full manuscript (default on a full build).")
    mode.add_argument("--library-only", action="store_true",
                      help="Record the paper check but allow an open proof obligation when grading the library.")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive.")
    if args.require_paper and args.module:
        parser.error("--require-paper requires a build of all source modules.")
    if not args.lean:
        parser.error("Pass --lean with the path to the Lean 4.19.0 executable.")
    lean = Path(args.lean).resolve()
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        raise SystemExit(f"Expected Lean 4.19.0, found {version}.")
    local = ROOT / ".lake/packages/mathlib"
    ml = (args.mathlib or (local if local.exists() else ROOT / "tmp/mathlib")).resolve()
    ml_oleans = ml / ".lake/build/lib/lean"
    if not (ml_oleans / "Mathlib/Analysis/PSeries.olean").is_file():
        parser.error("Obtain the dependencies with Lake and mathlib's cache, or pass --mathlib.")
    revision = subprocess.check_output(["git", "-C", str(ml), "rev-parse", "HEAD"], text=True).strip()
    if revision != MATHLIB_REV:
        raise SystemExit(f"Unexpected mathlib revision {revision}.")
    out = args.output.resolve()
    oleans = out / "oleans"
    # Lake-managed downstream dependencies sit next to mathlib. A standalone
    # mathlib checkout has its own .lake/packages directory.
    pkgroot = ml / ".lake/packages"
    if not (pkgroot / "batteries").exists():
        pkgroot = ml.parent
    search = [oleans, ml_oleans] + [
        p / ".lake/build/lib/lean" for p in sorted(pkgroot.iterdir()) if p.is_dir()
    ]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
    sources = {}
    for srcdir in [ROOT / "lean", ROOT / "mathlib"]:
        for p in srcdir.rglob("*.lean"):
            sources[".".join(p.relative_to(srcdir).with_suffix("").parts)] = p
    ordered = args.module or build_order(sources)
    checks = []
    (out / "logs").mkdir(parents=True, exist_ok=True)
    def compile_module(mod):
        path = sources[mod]
        module_path = Path(*mod.split("."))
        target = (oleans / module_path).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        cwd = ROOT / path.relative_to(ROOT).parts[0]
        command = [str(lean), "-o", str(target), str(path.relative_to(cwd))]
        result = subprocess.run(command, env=env, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = result.stdout.decode("utf-8", errors="replace")
        (out / "logs" / (mod + ".txt")).write_text(log, encoding="utf-8")
        print(f"{mod}   exit {result.returncode}", flush=True)
        if result.returncode or "uses 'sorry'" in log or "sorryAx" in log:
            raise SystemExit(log)
        audits = printed_axioms(log)
        for name, deps in audits.items():
            if set(deps) - STANDARD_AXIOMS:
                raise SystemExit(f"{name} has unexpected axioms {deps}.")
        return {"module": mod, "file": path.relative_to(ROOT).as_posix(),
                "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                "exit_code": result.returncode, "audited_declarations": audits}

    if args.jobs == 1 or args.module:
        checks = [compile_module(mod) for mod in ordered]
    else:
        depth = {}
        for mod in ordered:
            deps = re.findall(r"^import\s+([\w.]+)", sources[mod].read_text("utf-8"), re.M)
            depth[mod] = max((depth[dep] + 1 for dep in deps if dep in sources), default=0)
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            for _, batch in groupby(sorted(ordered, key=depth.get), key=depth.get):
                checks.extend(workers.map(compile_module, batch))
        by_module = {c["module"]: c for c in checks}
        checks = [by_module[mod] for mod in ordered]
    if not args.module:
        audit = library_axioms(lean, env, out, ordered)
        paper = paper_check(lean, env, out)
        record = {"lean": version, "mathlib_revision": revision, "modules": checks,
                  "module_count": len(checks),
                  "audited_declaration_count": len({name for c in checks for name in c["audited_declarations"]}),
                  "library_kernel_audit": audit,
                  "paper_check": paper, "general_conjecture_kernel_verified": paper["verified"]}
        (out / "verification.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
        if paper["status"] == "check_failed" or (not args.library_only and not paper["verified"]):
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
