"""Replay the same declarations as the axiom audit, one built target at a time."""
import os
from pathlib import Path
import sys

from check_axioms import audit_names


def replay(target, audit):
    names = audit_names(Path(audit).read_text())
    print(f"Replaying {len(names)} roots from {audit} in {target}", flush=True)
    # Use Lake's search path and propagate the checker's exit status directly.
    os.execvp("con-leche", [
        "con-leche", "--verified", "--progress=20%", "--olean",
        "--search-path=" + os.environ["LEAN_PATH"],
        *("--constant=" + name for name in names),
        target,
    ])


if __name__ == "__main__":
    replay(*sys.argv[1:])
