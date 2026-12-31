import GaussSecond.Classical.Auto
import GaussSecond.Classical.Reflection
import GaussSecond.Classical.Normal

/-!
# Counting marked reflections above an ambiguous class

Fix one improper automorphism R of a form F. The others are the products
R A(z) where A is the Pell parametrization. Proper changes of basis send
R A(z) to R A(z v²), and every such change is realized. The canonical
mirrors in the two normal types keep track of the marked reflection.
-/

namespace GaussSecond.ClassicalProof

open Pell

variable {D : ℤ}

private abbrev Fiber (F : Primitive D) := {N : Normal D // F.f.Proper N.val.f}

private def parity (N : Normal D) : ℤ := if N.val.f.b = 0 then 0 else 1

private theorem parity_cases (N : Normal D) : parity N = 0 ∨ parity N = 1 := by
  unfold parity
  split <;> simp

private theorem parity_spec (N : Normal D) : 2*N.val.f.b = parity N * N.val.f.a := by
  unfold parity
  split
  next h => simp [h]
  next h => rw [one_mul, N.property.resolve_left h]

private def Marks (F : Primitive D) (R : M) (z : Solution₁ F.f.disc) (N : Fiber F) : Prop :=
  ∃ P : M, P.det = 1 ∧ F.f.act P = N.val.val.f ∧
      R * F.f.auto z * P = P * mirror (parity N.val)

private theorem marks_normal (hn : ∀ z : ℤ, z^2 ≠ D)
    (F : Primitive D) (R : M) (hd : R.det = -1) (he : F.f.act R = F.f)
    (z : Solution₁ F.f.disc) : ∃ N : Fiber F, Marks F R z N := by
  have hn' : ∀ z : ℤ, z^2 ≠ F.f.disc := by rw [F.disc]; exact hn
  obtain ⟨P,m,hP,hm,hR,hb⟩ := normalize F.f hn' (R * F.f.auto z)
    (by simp [hd]) (by rw [Form.act_mul, he, Form.auto_act])
  have hproper : F.f.Proper (F.f.act P) := ⟨P,hP,rfl⟩
  obtain ⟨G,hG⟩ := F.move _ hproper
  have hnorm : G.f.b = 0 ∨ G.f.a = 2*G.f.b := by
    rw [hG]
    rcases hm with rfl|rfl <;> omega
  let N : Normal D := ⟨G,hnorm⟩
  have hpar : parity N = m := by
    apply mul_right_cancel₀ (G.f.a_ne (by rw [G.disc]; exact hn))
    change parity N * N.val.f.a = m * G.f.a
    rw [← parity_spec]
    change 2*G.f.b = m * G.f.a
    rwa [hG]
  refine ⟨⟨N, P, hP, hG.symm⟩, P,hP,hG.symm, ?_⟩
  change R * F.f.auto z * P = P * mirror (parity N)
  rwa [hpar]

private theorem marks_unique {F : Primitive D} {R : M} {z : Solution₁ F.f.disc}
    {N K : Fiber F} (h : Marks F R z N) (h' : Marks F R z K) : N = K := by
  obtain ⟨P,hP,eP,rP⟩ := h
  obtain ⟨Q,hQ,eQ,rQ⟩ := h'
  have hd : (P.adj * Q).det = 1 := by simp [hP,hQ]
  have hm : mirror (parity N.val) * (P.adj * Q) = P.adj * Q * mirror (parity K.val) := by
    have hP' : P.adj * (R * F.f.auto z) = mirror (parity N.val) * P.adj := by
      calc
        _ = P.adj * (R * F.f.auto z * P) * P.adj := by
          rw [mul_assoc _ _ P.adj, mul_assoc _ P P.adj, M.mul_adj hP, mul_one]
        _ = _ := by rw [rP, ← mul_assoc P.adj, M.adj_mul hP, one_mul]
    rw [← mul_assoc, ← hP', mul_assoc, rQ, ← mul_assoc]
  have hh := (normal_unique N.val.val.f (parity_cases N.val) (parity_cases K.val)
    _ hd hm).1
  rw [← eP, ← Form.act_mul, ← mul_assoc, M.mul_adj hP, one_mul, eQ] at hh
  exact Subtype.ext (Subtype.ext (Primitive.ext (hh.trans eP).symm))

private theorem marks_all (hn : ∀ z : ℤ, z^2 ≠ D)
    (F : Primitive D) (R : M) (hd : R.det = -1) (he : F.f.act R = F.f)
    (N : Fiber F) : ∃ z, Marks F R z N := by
  have hn' : ∀ z : ℤ, z^2 ≠ F.f.disc := by rw [F.disc]; exact hn
  obtain ⟨P,hP,eP⟩ := N.property
  let S := P * mirror (parity N.val) * P.adj
  have hS : S.det = -1 := by
    have hmd : (mirror (parity N.val)).det = -1 := by simp [mirror,M.det]
    simp [S,hP,hmd]
  have hE : F.f.act S = F.f := by
    unfold S
    rw [Form.act_mul, Form.act_mul, eP, mirror_act _ (parity_spec N.val), ← eP,
      ← Form.act_mul, M.mul_adj hP, Form.act_one]
  obtain ⟨z,hz⟩ := F.f.auto_surj hn' F.prim (R*S) (by simp [hd,hS])
    (by rw [Form.act_mul,he,hE])
  refine ⟨z,P,hP,eP,?_⟩
  rw [hz, ← mul_assoc R, reflect_sq F.f hn' R hd he, one_mul]
  unfold S
  rw [mul_assoc, M.adj_mul hP, mul_one]

private theorem conjugate {f : Form} (R : M) (hd : R.det = -1) (he : f.act R = f)
    (z v : Solution₁ f.disc) :
    R * f.auto z * f.auto v = f.auto v * (R * f.auto (z * v^2)) := by
  have h := f.auto_reflect R hd he v⁻¹
  rw [inv_inv] at h
  rw [← mul_assoc (f.auto v), ← h, mul_assoc, mul_assoc, ← f.auto_mul, ← f.auto_mul,
    show v⁻¹ * (z * v^2) = z*v by rw [mul_left_comm, sq, inv_mul_cancel_left]]

private theorem marks_square {F : Primitive D} {R : M} (hd : R.det = -1)
    (he : F.f.act R = F.f) {N : Fiber F} {z : Solution₁ F.f.disc}
    (v : Solution₁ F.f.disc) (h : Marks F R (z*v^2) N) : Marks F R z N := by
  obtain ⟨P,hP,eP,rP⟩ := h
  refine ⟨F.f.auto v * P, by simp [hP], by rw [Form.act_mul, Form.auto_act, eP], ?_⟩
  rw [← mul_assoc, conjugate R hd he, mul_assoc, rP, ← mul_assoc]

private theorem marks_relation (hn : ∀ z : ℤ, z^2 ≠ D)
    {F : Primitive D} {R : M} (hd : R.det = -1) (he : F.f.act R = F.f)
    {N : Fiber F} {z w : Solution₁ F.f.disc} (h : Marks F R z N) (h' : Marks F R w N) :
    ∃ v, w = z * v^2 := by
  have hn' : ∀ z : ℤ, z^2 ≠ F.f.disc := by rw [F.disc]; exact hn
  obtain ⟨P,hP,eP,rP⟩ := h
  obtain ⟨Q,hQ,eQ,rQ⟩ := h'
  obtain ⟨v,hv⟩ := F.f.auto_surj hn' F.prim (P*Q.adj) (by simp [hP,hQ]) (by
    rw [Form.act_mul, eP, ← eQ, ← Form.act_mul, M.mul_adj hQ, Form.act_one])
  have hp : F.f.auto v * Q = P := by rw [hv,mul_assoc,M.adj_mul hQ,mul_one]
  rw [← hp, ← mul_assoc, conjugate R hd he, mul_assoc (F.f.auto v), mul_assoc (F.f.auto v) Q] at rP
  have eq : R * F.f.auto (z*v^2) * Q = R * F.f.auto w * Q := by
    have rP := congrArg ((F.f.auto v).adj * ·) rP
    rw [← mul_assoc, M.adj_mul (F.f.auto_det v), one_mul, ← mul_assoc,
      M.adj_mul (F.f.auto_det v), one_mul] at rP
    exact rP.trans rQ.symm
  have eq := congrArg (fun T => R * T * Q.adj) eq
  rw [← mul_assoc R, ← mul_assoc R, reflect_sq F.f hn' R hd he, one_mul,
    mul_assoc, M.mul_adj hQ, mul_one, ← mul_assoc R, ← mul_assoc R,
    reflect_sq F.f hn' R hd he, one_mul, mul_assoc, M.mul_adj hQ, mul_one] at eq
  exact ⟨v, F.f.auto_inj hn' eq.symm⟩

/-- Exactly four normal representatives lie over each indefinite ambiguous
class. Exactly two lie over each positive definite ambiguous class. -/
theorem normal_fiber (hn : ∀ z : ℤ, z^2 ≠ D) (F : Primitive D) (R : M)
    (hd : R.det = -1) (he : F.f.act R = F.f) :
    Nonempty ({N : Normal D // F.f.Proper N.val.f} ≃ Fin (if 0 < D then 4 else 2)) := by
  have hn' : ∀ z : ℤ, z^2 ≠ F.f.disc := by rw [F.disc]; exact hn
  obtain ⟨rep,hrep⟩ := pell_reps hn'
  choose N hN using fun i => marks_normal hn F R hd he (rep i)
  have hi : Function.Injective N := by
    intro i j hij
    have h := hN i
    rw [hij] at h
    obtain ⟨v,hv⟩ := marks_relation hn hd he h (hN j)
    exact (hrep (rep j)).unique ⟨v,hv⟩ ⟨1,by simp⟩
  have hs : Function.Surjective N := by
    intro A
    obtain ⟨z,hz⟩ := marks_all hn F R hd he A
    obtain ⟨i,⟨v,rfl⟩,_⟩ := hrep z
    exact ⟨i,marks_unique (hN i) (marks_square hd he v hz)⟩
  have e := (Equiv.ofBijective N ⟨hi,hs⟩).symm
  have hc : (if 0 < D then 4 else 2 : ℕ) = (if 0 < F.f.disc then 4 else 2) := by rw [F.disc]
  rw [hc]
  exact ⟨e⟩

end GaussSecond.ClassicalProof
