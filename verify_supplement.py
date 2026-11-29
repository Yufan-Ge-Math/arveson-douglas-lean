"""Check the additional annotations against a completed strict project build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from verify import MATHLIB_REV, STANDARD_AXIOMS, printed_axioms

ROOT = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True, help="Existing successful strict build")
    args = parser.parse_args()
    lean, ml, build = (p.resolve() for p in (args.lean, args.mathlib, args.build))
    strict_path = build / "verification.json"
    record = json.loads(strict_path.read_text("utf-8"))
    if not record["paper_check"]["verified"] or record["paper_check"]["open_goals"]:
        raise SystemExit("A verified unconditional main theorem is required.")
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    revision = subprocess.check_output(["git", "-C", str(ml), "rev-parse", "HEAD"], text=True).strip()
    if version != record["lean"] or revision != record["mathlib_revision"] or revision != MATHLIB_REV:
        raise SystemExit("Compiler or mathlib differs from the strict build.")
    for entry in record["modules"] + [record["paper_check"], record["library_kernel_audit"]]:
        sha = entry["sha256"] if "sha256" in entry else entry["source_sha256"]
        if digest(ROOT / entry["file"]) != sha:
            raise SystemExit("Source changed since the strict build: " + entry["file"])
    destination = build / "supplement"
    destination.mkdir(parents=True, exist_ok=True)
    packages = ml / ".lake/packages"
    if not (packages / "batteries").is_dir():
        packages = ml.parent
    paths = [build / "oleans", destination, ml / ".lake/build/lib/lean"]
    paths.extend(p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    checks = ROOT / "checks"
    entries = {}
    # Place standalone, checked auxiliary modules next to one another so downstream
    # checks can import them. The formal library build remains independently reusable.
    for name in SUPPLEMENTS + ["KernelReplay"]:
        file = checks / (name + ".lean")
        if name == "KernelReplay":
            arguments = ["--run", file.name, str(ROOT)]
        else:
            arguments = ["-o", str(destination / (name + ".olean")), file.name]
        proc = subprocess.run([str(lean), *arguments], cwd=checks, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        logpath = destination / (name + ".txt")
        logpath.write_bytes(proc.stdout)
        log = proc.stdout.decode("utf-8", errors="replace")
        if proc.returncode or "sorryAx" in log or "uses 'sorry'" in log:
            raise SystemExit(log or f"{name}: exit {proc.returncode}")
        audits = printed_axioms(log)
        if name == "KernelReplay":
            if "KernelReplay VERIFIED:" not in log or "zero local modules and zero local declarations" not in log:
                raise SystemExit("Missing the replay's acceptance message.")
        elif not audits or any(set(deps) - STANDARD_AXIOMS for deps in audits.values()):
            raise SystemExit(f"{name}: missing or unexpected theorem axioms")
        entries[name] = {"file": file.relative_to(ROOT).as_posix(), "source_sha256": digest(file),
                         "log_sha256": digest(logpath), "exit_code": proc.returncode,
                         "printed_axioms": audits}
        print(name, "verified", flush=True)
    result = {"main_build_record_sha256": digest(strict_path), "checks": entries}
    (destination / "verification.json").write_text(json.dumps(result, indent=2) + "\n", "utf-8")
    return 0


SUPPLEMENTS = ["SingularValues", "SingularExpansion", "SpectralEndpoint", "SpectralMultiplicity",
               "GradedSingularFamily", "CompletedSpectralTheorem", "SpectralAxioms"]


if __name__ == "__main__":
    sys.exit(main())
