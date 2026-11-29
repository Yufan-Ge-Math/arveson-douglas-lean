"""Check all files listed in this review archive's SHA256SUMS."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
lines = (root / "SHA256SUMS").read_text("utf-8").splitlines()
errors = []
for line in lines:
    expected, name = line.split("  ", 1)
    path = root / name
    if not path.is_file() or sha256(path.read_bytes()).hexdigest() != expected:
        errors.append(name)
if errors:
    raise SystemExit("Missing or changed files:\n" + "\n".join(errors))
print(f"Verified SHA-256 for {len(lines)} files.")
