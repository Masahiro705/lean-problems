"""Extract only the elementary forest, arithmetic and decoding code from magna.
All generated Lean sources are rebuilt. No upstream binaries or data are used.
"""
from pathlib import Path
import os
import subprocess

ROOT = Path(__file__).resolve().parent
PIN = "9c7f0b21626408b94371b42453cdb8e48aa37bdc"
URL = "https://github.com/magna2645/sigma4-noninjectivity.git"
SRC = Path(os.environ.get("SIGMA4_SOURCE", ROOT / "build" / "upstream")).resolve()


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
    git("diff", "--exit-code", PIN, "--", "lean/S4Lean")


def read(name):
    return git("show", f"{PIN}:lean/S4Lean/{name}.lean")


def emit(name, src):
    dest = ROOT / "S4Lean" / f"{name}.lean"
    if dest.exists() and dest.read_text() != src:
        raise SystemExit(f"Move stale generated source {dest} before preparing again")
    if not dest.exists():
        dest.write_text(src)


def between(text, start, stop):
    i = text.index(start)
    return text[i:text.index(stop, i)]


def prepare():
    checkout()
    emit("Arithmetic", read("Arithmetic").replace(
        "import Mathlib.NumberTheory.ArithmeticFunction\n",
        "import Mathlib.NumberTheory.ArithmeticFunction.Misc\n"
    ).replace("dvd_finset_prod_iff", "dvd_finsetProd_iff"))
    emit("Mask", read("Mask").replace("if_false", "ite_false").replace("if_true", "ite_true"))
    emit("Forest", read("Forest").replace("import Mathlib.Analysis.SpecialFunctions.Log.Basic\n",
                                         "import Mathlib.Algebra.BigOperators.Ring.Finset\n"))
    emit("Compute", read("Compute").replace("if_pos", "ite_eq_left"))
    pratt = read("Pratt").split("/-- The candidate, the Lucas witness")[0]
    emit("Pratt", pratt.replace("dif_pos", "dite_eq_left").replace(
        "if_pos", "ite_eq_left").replace("if_neg", "ite_eq_right") + "end Sigma4.Pratt\n")
    for name in ("PrimeTable", "Sparse", "Packed"):
        emit(name, read(name))

    # Base supplies folds, Lucas tests and rooted incidence data. Tests.lean
    # defines the new witness and integer inequalities. Core retains slot checks.
    core = read("Core")
    emit("Base", core[:core.index("def centralPower")] +
         between(core, "namespace Pratt", "/-- Shapes and non-selected") + "end Sigma4\n")
    tail = core[core.index("abbrev base"):]
    tail = tail.replace("a (col j + 4) + 2*k", "a (col j + 4) + 4*k")
    tail = tail.replace(between(tail, "    cost :=", "    primes :="), """\
    lo := fun v k => a (rev (G+1+v.val) k.val + 2)
    hi := fun v k => a (rev (G+1+v.val) k.val + 3)
    hint := fun v => a (col (G+1+v.val) + 3)
    table := fun k => a (a (col 0 + 3) + k)
""")
    tail = tail.replace("label := fun q => a (col (index q))",
                        "label := fun q => a (col (index q)) + 4294967296 * a (col (index q) + 2)")
    emit("Core", """import S4Lean.Tests
namespace Sigma4
namespace Witness
variable {n r g u : Nat} (w : Witness n r g u)

""" + tail)

    # The geometry alone. All old distribution, price and logarithm
    # arguments are omitted. Selection.lean gives the new counting proof.
    sel = read("Selection")
    emit("Basic", "import Mathlib.Algebra.BigOperators.Fin\nimport Mathlib.Algebra.Order.BigOperators.Ring.Finset\n" + sel[:sel.index("import S4Lean.Binomial")] + "\n" +
         between(sel, "namespace Sigma4", "abbrev Good") +
         between(sel, "namespace Forest", "def BinBound").replace(
             "bits, T.decode_child]\n", "bits, T.decode_child]\n    rfl\n") +
         between(sel, "variable [Fintype U]", "def loss") + "end Forest\nend\nend Sigma4\n")
    chk = read("Checker")
    emit("Tree", "import S4Lean.Basic\nimport S4Lean.Compute\n\n" +
         between(chk, "namespace Sigma4", "namespace Witness") + "end Sigma4\n")
    emit("Checker", """import S4Lean.Bridge
import S4Lean.Sparse
import S4Lean.PrimeTable

namespace Sigma4
open Finset

""" + between(chk, "namespace Witness", "theorem select") +
         chk[chk.index("/-- The only hypothesis"):])
    print(f"Prepared Lean source from {PIN}")


if __name__ == "__main__":
    prepare()
