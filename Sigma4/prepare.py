"""Materialize the required modules from magna's fixed public Git tree.

No upstream .olean files are used. All adapted modules are rebuilt locally.
"""
from pathlib import Path
import os
import subprocess

ROOT = Path(__file__).resolve().parent
URL = "https://github.com/magna2645/sigma4-noninjectivity.git"
PIN = "9c7f0b21626408b94371b42453cdb8e48aa37bdc"
SRC = Path(os.environ.get("SIGMA4_SOURCE", ROOT / "build" / "upstream")).resolve()
MODULES = """Arithmetic Budget Checker Compute Core Forest Mask Packed Pratt
Prices PrimeTable Selection Sparse Weights""".split()


def git(*args):
    return subprocess.check_output(["git", "-C", SRC, *args], text=True)


def checkout():
    if not SRC.exists():
        SRC.mkdir(parents=True)
        git("init", "-q")
        git("fetch", "-q", "--depth=1", URL, PIN)
        git("checkout", "-q", "--detach", PIN)
    if git("rev-parse", "HEAD").strip() != PIN:
        raise SystemExit(f"Expected {PIN} at {SRC}")
    git("diff", "--exit-code", PIN, "--", "lean/S4Lean", "verify.sh", "verification", "data")


def adapt(name, text):
    def replace(old, new):
        nonlocal text
        if old not in text:
            raise ValueError(f"{name} lacks {old!r}")
        text = text.replace(old, new)

    def omit(start, stop):
        nonlocal text
        text = text[:text.index(start)] + text[text.index(stop, text.index(start)):]

    # API updates from Lean 4.24 / Mathlib 4.24 to 4.34.1.
    if name == "Arithmetic":
        replace("import Mathlib.NumberTheory.ArithmeticFunction\n",
                "import Mathlib.NumberTheory.ArithmeticFunction.Misc\n")
        replace("dvd_finset_prod_iff", "dvd_finsetProd_iff")
    if name in ("Compute", "Pratt"):
        if name == "Pratt":
            replace("dif_pos", "dite_eq_left")
            replace("if_neg", "ite_eq_right")
        replace("if_pos", "ite_eq_left")
    if name == "Mask":
        replace("if_false", "ite_false")
        replace("if_true", "ite_true")
    if name in ("Budget", "Weights"):
        replace("Real.log_prod _ _ ", "Real.log_prod ")
    if name == "Weights":
        replace("prod_le_one (", "prod_le_one₀ (")
        omit("/-- A lower bound on the logarithm", "end Sigma4")

    # Keep the packed layout. For sorted columns ignore the stored binomial
    # charge and compute the new charge entirely inside Lean.
    if name == "Core":
        replace("import Init", "import S4Lean.Charges")
        omit("def binEntry", "/-- Adjacent comparisons")
        replace("binTest", "quadraticTest")
        replace("price := fun v => a (col (G+1+v.val) + 2)",
                "price := fun v => if a (col (G+1+v.val) + 3) == 1 then\n"
                "      (cached (size v + 1)).getD 0 else a (col (G+1+v.val) + 2)")
    if name == "Prices":
        omit("theorem binTable_get", "theorem rising_injective")
    if name == "Selection":
        replace("bits, T.decode_child]\n", "bits, T.decode_child]\n    rfl\n")
        replace("import S4Lean.Binomial", "import S4Lean.Sound")
        omit("def BinBound", "def Accept")
        replace("BinBound d c", "quadraticCheck d c = true")
        replace("binom_weight_bound", "cost_of_flips")
    if name == "Checker":
        replace("binTest_sound", "test_sound")
    return text


if __name__ == "__main__":
    checkout()
    for name in MODULES:
        src = git("show", f"{PIN}:lean/S4Lean/{name}.lean")
        dest = ROOT / "S4Lean" / f"{name}.lean"
        content = adapt(name, src)
        if dest.exists() and dest.read_text() != content:
            raise SystemExit(f"Refusing to overwrite edits in {dest}. Move that file first.")
        if not dest.exists():
            dest.write_text(content)
    print(f"Prepared {len(MODULES)} Lean modules from {PIN}")
