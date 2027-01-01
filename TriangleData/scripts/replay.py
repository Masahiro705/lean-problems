"""Check a target's audited theorems and their dependencies with con-leche."""
import hashlib
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile

from check_axioms import audit_names


def check_roots(path, names):
    """Require a theorem with a proof for every requested name in the export."""
    missing = {tuple(name.split(".")) for name in names}
    # The export represents names by indices into a table of prefixes.
    prefixes = {0: ()}
    with path.open("rb") as stream:
        for line in stream:
            # Skip the millions of expression records. con-leche reads the full file.
            if b'"in"' not in line and b'"thm"' not in line:
                continue
            record = json.loads(line)
            if "in" in record and "str" in record:
                part = record["str"]
                if part["pre"] in prefixes:
                    prefixes[record["in"]] = prefixes[part["pre"]] + (part["str"],)
            elif "thm" in record:
                thm = record["thm"]
                if "value" in thm:
                    missing.discard(prefixes.get(thm["name"]))
    if missing:
        raise ValueError(f"Missing exported proofs: {sorted('.'.join(n) for n in missing)}")


def replay(target, audit):
    checker = Path(os.environ.get("CON_LECHE") or shutil.which("con-leche") or "")
    expected = "ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621"
    if not checker.is_file() or hashlib.sha256(checker.read_bytes()).hexdigest() != expected:
        raise ValueError("Set CON_LECHE to the pinned v4.38.0-rc2 Linux checker. See README.md.")
    print(f"Checker SHA-256 {expected}", flush=True)
    names = audit_names(Path(audit).read_text())
    # Export with the very same Lean release that built the library.
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "proof.ndjson"
        with path.open("wb") as output:
            subprocess.run(["leanexport", target, "--", *names], stdout=output, check=True)
        check_roots(path, names)
        print(f"Replaying {len(names)} roots from {audit} in {target}", flush=True)
        subprocess.run([checker.resolve(), "--verified", "--jobs=3", "--progress=20%", path], check=True)


if __name__ == "__main__":
    replay(*sys.argv[1:])
