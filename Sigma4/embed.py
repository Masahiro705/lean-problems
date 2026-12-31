"""Encode the checked word arrays as printable Lean strings via include_str."""
from pathlib import Path
import sys
import numpy as np


def prepare(path):
    target = path / "Certificate"
    target.mkdir()
    imports, definitions = [], []
    for label in ("matrix", "primes"):
        source = path / (label + ".bin")
        if source.stat().st_size % 4:
            raise ValueError("incomplete 32-bit word")
        words = np.memmap(source, dtype="<u4", mode="r")
        entries = []
        step = 1 << 22
        for index, start in enumerate(range(0, len(words), step)):
            name = f"{label}{index:03}"
            block = np.array(words[start:start + step])
            buf = np.zeros((len(block), 5), np.uint8)
            for dest in buf.T:
                dest[:] = 33 + block % 85
                block //= 85
            buf.tofile(target / f"{name}.txt")
            entries.append(name)
        if not entries:
            raise ValueError("empty table")
        definitions.append(f"def {label} : Array String := #[{', '.join(entries)}]")
        for k in range(0, len(entries), 4):
            module = f"Block{len(imports):03}"
            imports.append(f"import Certificate.{module}")
            decls = [f'def {e} : String := include_str "{e}.txt"' for e in entries[k:k+4]]
            emit(target, module, ["import Init"], decls)
    emit(target, "Data", imports, definitions)


def emit(folder, name, imports, decls):
    src = [*imports, "namespace Sigma4.Certificate", *decls, "end Sigma4.Certificate"]
    (folder / (name + ".lean")).write_text("\n".join(src) + "\n")


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
