"""Compile the manuscript-facing statement against a completed project rebuild."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

from verify import MATHLIB_REV, STANDARD_AXIOMS, printed_axioms


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True)
    args = parser.parse_args()
    lean = args.lean.resolve()
    mathlib = args.mathlib.resolve()
    build = args.build.resolve()
    strict = build / "verification.json"
    extra = build / "supplement" / "verification.json"
    core = json.loads(strict.read_text("utf-8"))
    supplement = json.loads(extra.read_text("utf-8"))
    if not core["paper_check"]["verified"] or supplement["main_build_record_sha256"] != sha256(strict):
        raise SystemExit("A matching strict and supplemental build is required.")
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    revision = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    if version != core["lean"] or revision != core["mathlib_revision"] or revision != MATHLIB_REV:
        raise SystemExit("The toolchain or mathlib revision differs from the strict run.")
    packages = mathlib / ".lake/packages"
    if not (packages / "batteries").is_dir():
        packages = mathlib.parent
    search = [build / "oleans", build / "supplement", mathlib / ".lake/build/lib/lean"]
    search.extend(p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
    source = Path(__file__).resolve().parent / "review/ManuscriptTheorem.lean"
    out = build / "review"
    out.mkdir(exist_ok=True)
    log = out / "ManuscriptTheorem.txt"
    proc = subprocess.run([str(lean), "-o", str(out / "ManuscriptTheorem.olean"), source.name],
                          cwd=source.parent, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_bytes(proc.stdout)
    content = proc.stdout.decode("utf-8")
    print(content, end="")
    audit = printed_axioms(content)
    targets = ["ADMath.ManuscriptReview.theorem_one_one", "ADMath.CompletedSpectralTheorem.homogeneous"]
    accepted = (proc.returncode == 0 and "uses 'sorry'" not in content and "sorryAx" not in content
                and all(name in audit and set(audit[name]) <= STANDARD_AXIOMS for name in targets))
    record = {"file": "review/ManuscriptTheorem.lean", "source_sha256": sha256(source),
              "main_build_sha256": sha256(strict), "supplement_build_sha256": sha256(extra),
              "log_sha256": sha256(log), "lean_exit_code": proc.returncode,
              "axioms": audit, "verified": accepted}
    (out / "verification.json").write_text(json.dumps(record, indent=2) + "\n", "utf-8")
    return 0 if accepted else 1


if __name__ == "__main__":
    raise SystemExit(main())
