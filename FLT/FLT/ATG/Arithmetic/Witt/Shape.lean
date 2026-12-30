-- Consolidated from FLTspeedrun proof-lines for lean-problems/FLT (Apache-2.0). See NOTICE.
module
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.FieldTheory.Perfect
public import FLT.ATG.Spectral.Profile.Shape
import Mathlib.RingTheory.WittVector.Identities

section
-- Revised for ShortFLT9, adapted from OpenAI.
@[expose] public noncomputable section
/-!
# A wrapper around truncated Witt vectors

Mathlib's truncated Witt vectors are definitionally ordinary functions,
so truncated Witt vector operations and pointwise operations (and the
operations for different primes) coexist on defeq types. Our wrapper is a
structure, and the ring operations are kept opaque. We provide explicit
maps on coefficients, a quotient map from the infinite Witt vectors
and a ring equivalence back to Mathlib's type.
-/

namespace OAI.NumberTheory.ABC.Witt
/-- Truncated Witt vectors of length `s`. -/
structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R

namespace W
variable {p s : ℕ} {R S : Type*}
@[ext] theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)

/-- Equivalence with the slots. -/
def slotEquiv : W p s R ≃ (Fin s → R) := ⟨slot, mk, fun _ => rfl, fun _ => rfl⟩

variable [Fact p.Prime] [CommRing R] [CommRing S]
/-- Forgetful equivalence with Mathlib. -/
def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩

/-- Opaque implementation to avoid unfolding Witt operations. -/
opaque setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  ⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩

instance : CommRing (W p s R) := setup.val

/-- Ring equivalence with Mathlib. -/
def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2

/-- Quotient map from full Witt vectors. -/
def ofFull : WittVector p R →+* W p s R := mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)
@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) : (ofFull x).slot j = x.coeff j := rfl
theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)

/-- A constructor for homomorphisms out of `W`. -/
def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]

/-- Apply a ring map slot-wise. -/
def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) : W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
    (by intro x; ext j; simp)

/-- Base slot as a ring homomorphism. -/
def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)

/-- Teichmüller lift. -/
def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }

/-- Truncate to shorter length. -/
def trunc {t : ℕ} (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)
@[simp] theorem slot_zero (j : Fin s) : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]

@[simp] theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) : (map f x).slot j = f (x.slot j) := rfl
theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl
@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by rfl
@[simp] theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl
@[simp] theorem map_teich {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (x : R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  ext; simp [apply_ite f]

open WittVector MvPolynomial
/-- Compare the ghost components of two polynomial maps over an arbitrary
ring. Multiplying each slot by the indicated power scales all terms in
ghost component n by the same factor, r^(p^n). -/
private theorem scale_full (r : R) (x : WittVector p R) :
    teichmuller p r * x = .mk p fun i => r ^ (p^i) * x.coeff i := by
  have ht : IsPoly p (fun _ _ y => teichmuller p (y.coeff 0)) := by
    refine ⟨⟨fun j => if j = 0 then X 0 else 0, fun A _ y => ?_⟩⟩
    funext j
    change (if j = 0 then y.coeff 0 else 0) = _
    split <;> simp_all
  have hs : IsPoly₂ p (fun _ _ y z => .mk p fun i => y.coeff 0 ^ (p^i) * z.coeff i) := by
    refine ⟨⟨fun i => X (0,0) ^ (p^i) * X (1,i), fun A _ y z => ?_⟩⟩
    ext i; simp [peval, Function.uncurry]
  have h := IsPoly₂.comp (hh := mulIsPoly₂) (hf := ht) (hg := idIsPolyI' p)
  have e := h.ext hs (by
    intro A _ y z n
    rw [map_mul, ghostComponent_teichmuller, ghostComponent_apply, ghostComponent_apply,
      aeval_wittPolynomial, aeval_wittPolynomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    change _ = _ * (y.coeff 0 ^ (p^i) * z.coeff i) ^ (p^(n-i))
    rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi))]
    exact mul_left_comm ..) R (teichmuller p r) x
  simpa using e

/-- Multiplication by a Teichmüller representative acts diagonally. -/
theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  change (ofFull (teichmuller p r) * _).slot _ = _
  rw [← map_mul, scale_full]
  rfl
end W
end OAI.NumberTheory.ABC.Witt
end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
@[expose] public noncomputable section
open OAI.NumberTheory.Beal.Profile
namespace OAI.NumberTheory.ABC.Witt.W
variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}
/-! ## Truncated operations -/

lemma trunc_surjective (h : m ≤ n) : Function.Surjective (trunc (p := p) (R := R) h) := by
  exact ofFull_surjective.of_comp (g := ofFull)

@[simp] lemma trunc_teich (h : m ≤ n) (x : R) : trunc (p := p) h (teich x) = teich x := rfl


open WittVector in
/-- In a vector of length n+1 only the constant coefficient survives n shifts. -/
private lemma final_shift (x : WittVector p R) :
    ofFull (s := n+1) (verschiebung^[n] x) =
    mk fun j => if j.val = n then x.coeff 0 else 0 := by
  ext j
  rw [slot_ofFull]
  by_cases h : j.val = n
  · simpa [h] using iterate_verschiebung_coeff x n 0
  · simpa [h] using iterate_verschiebung_coeff_eq_zero x (show j.val < n by omega)

open WittVector in
/-- Embedding into the final coordinate of W of length n+1. -/
def final : R →+ W p (n+1) R where
  toFun x := mk fun j => if j.val = n then x else 0
  map_zero' := by ext; simp
  map_add' x y := by
    have h := final_shift (n := n) (teichmuller p x + teichmuller p y)
    rw [iterate_map_add, map_add, final_shift, final_shift, add_coeff_zero,
      teichmuller_coeff_zero, teichmuller_coeff_zero] at h
    exact h.symm

@[simp] lemma slot_final (x : R) (j : Fin (n+1)) :
    (final (p := p) x).slot j = if j.val = n then x else 0 := rfl
@[simp] lemma map_final (f : R →+* T) (x : R) :
    map (p := p) (s := n+1) f (final x) = final (f x) := by
  ext; simp [apply_ite f]

lemma exact_final : Function.Exact final (trunc (p := p) (R := R) (n.le_succ)) := by
  intro x
  constructor
  · intro hx
    refine ⟨x.slot (Fin.last n), ?_⟩
    ext j
    rw [slot_final]; split
    · rename_i hj; rw [show Fin.last n = j from Fin.ext hj.symm]
    · let k : Fin n := ⟨j, by omega⟩
      rw [← show (k.castLE n.le_succ) = j from rfl, ← slot_trunc, hx, slot_zero]
  · rintro ⟨x,rfl⟩
    ext
    rw [slot_trunc, slot_final, Fin.val_castLE, ite_eq_right (by omega), slot_zero]

private def ghostFun (x : W p (n+1) R) :=
  ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val))
private lemma ghostFun_ofFull (x : WittVector p R) :
    ghostFun (n := n) (ofFull x) = WittVector.ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The final ghost map. -/
@[no_expose] def ghost : W p (n+1) R →+* R :=
  ofDesc ghostFun (WittVector.ghostComponent _) ghostFun_ofFull
lemma ghost_ofFull (x : WittVector p R) :
    ghost (n := n) (ofFull x) = WittVector.ghostComponent n x := ghostFun_ofFull _
private lemma ghost_def' (x : W p (n+1) R) : ghost x = ghostFun x := rfl
lemma ghost_def (x : W p (n+1) R) :
    ghost x = ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val)) := ghost_def' x
@[simp] lemma ghost_teich (x : R) : ghost (n := n) (p := p) (teich x) = x ^ (p ^ n) := by
  change ghost (n := n) (ofFull (WittVector.teichmuller p x)) = _
  rw [ghost_ofFull, WittVector.ghostComponent_teichmuller]

lemma ghost_map (f : R →+* T) (x : W p (n+1) R) : ghost (map f x) = f (ghost x) := by
  simp [ghost_def]

lemma ghost_dvd (x : W p (n+1) R) : (p : R) ∣ base x ^ (p ^ n) - ghost x := by
  rw [ghost_def, Fin.sum_univ_succ, base_apply, Fin.val_zero, pow_zero,
    Nat.sub_zero, one_mul, sub_add_cancel_left, dvd_neg]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _

instance [Finite R] : Finite (W p n R) := Finite.of_equiv _ slotEquiv.symm

/-! ## Weighted shape -/

variable (p n)
/-- W with the usual positive grading. -/
abbrev shape : Shape where
  X := W p n
  group := by intros; infer_instance
  D := Fin n
  w i := p ^ i.val
  pos i := pow_pos (Fact.out (p := p.Prime)).pos _
  coord := slotEquiv
  map f := (map f).toAddMonoidHom
  scale r := AddMonoidHom.mulLeft (teich r)
  coord_map _ _ _ := rfl
  coord_scale := slot_teich_mul

abbrev final_op : Shape.Unary (p^n) 1 .id (shape p (n+1)) where
  f := final
  map_f := map_final
  f_scale c x := by
    ext j
    change slot (p := p) (final (c ^ (p^n) * x)) j = slot (p := p) (teich (c ^ 1) * final x) j
    rw [slot_teich_mul, slot_final, slot_final, pow_one]
    split <;> simp_all

lemma reflects_final : (final_op p n).Reflects := by
  exact fun _ => ⟨Fin.last n, ((mul_one _).trans (one_mul _).symm), fun x => ite_eq_left rfl⟩

abbrev ghost_op : Shape.Unary 1 (p^n) (shape p (n+1)) .id where
  f := ghost.toAddMonoidHom
  map_f f x := (ghost_map f x).symm
  f_scale c x := by simp

abbrev mul_op : Shape.Bilin (shape p n) (shape p n) (shape p n) where
  f := AddMonoidHom.mul
  map_f f := map_mul (map f)
  scale_l c := mul_assoc (teich c)
  scale_r c x := mul_left_comm x (teich c)

variable {n}
abbrev trunc_op (h : m ≤ n) : Shape.Unary 1 1 (shape p n) (shape p m) where
  f := (trunc h).toAddMonoidHom
  map_f _ _ := rfl
  f_scale c x := map_mul (trunc h) (teich (c ^ 1)) x
end OAI.NumberTheory.ABC.Witt.W
end
end
