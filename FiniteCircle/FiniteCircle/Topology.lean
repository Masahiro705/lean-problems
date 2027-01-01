import FiniteCircle.Fence
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Connected.Clopen

open Set Filter Topology unitInterval
namespace FiniteCircle

variable {A B : Type*} [PartialOrder A] [PartialOrder B]
  [TopologicalSpace A] [TopologicalSpace B] [Topology.IsUpperSet A] [Topology.IsUpperSet B]

def asContinuous (f : A →o B) : C(A,B) :=
  ⟨f, IsUpperSet.monotone_iff_continuous.mp f.monotone⟩

def asOrder (f : C(A,B)) : A →o B :=
  ⟨f, IsUpperSet.monotone_iff_continuous.mpr f.continuous⟩

noncomputable def comparisonHomotopy {f g : A →o B} (h : f ≤ g) :
    (asContinuous f).Homotopy (asContinuous g) := by
  classical
  let H : I × A → B := fun p => if p.1 = 0 then f p.2 else g p.2
  have hc : Continuous H := by
    rw [continuous_def]
    intro s hs
    have hu := IsUpperSet.isOpen_iff_isUpperSet.mp hs
    have he : H ⁻¹' s = (univ ×ˢ (f ⁻¹' s)) ∪ ({0}ᶜ ×ˢ (g ⁻¹' s)) := by
      ext p
      by_cases hp : p.1=0
      · simp [H,hp]
      · simp [H,hp]
        exact fun h' => hu (h p.2) h'
    rw [he]
    exact (isOpen_univ.prod ((asContinuous f).continuous.isOpen_preimage _ hs)).union
      (isClosed_singleton.isOpen_compl.prod ((asContinuous g).continuous.isOpen_preimage _ hs))
  exact ⟨⟨H,hc⟩,by intro x; simp [H,asContinuous],by intro x; simp [H, asContinuous, one_ne_zero]⟩

theorem Fence.homotopic {f g : A →o B} (h : Fence f g) :
    (asContinuous f).Homotopic (asContinuous g) := by
  induction h with
  | rel f g h => exact ⟨comparisonHomotopy h⟩
  | refl => exact ContinuousMap.Homotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Stong's comparison criterion. Finiteness is needed of the source only.
No inference from a mere weak homotopy equivalence is used. -/
theorem fence_of_homotopic [Finite A] {f g : A →o B}
    (h : (asContinuous f).Homotopic (asContinuous g)) : Fence f g := by
  classical
  obtain ⟨H⟩ := h
  let F : I → A →o B := fun t => asOrder (H.toContinuousMap.comp ⟨fun a => (t,a), continuous_const.prodMk continuous_id⟩)
  have hnear (t : I) : ∀ᶠ s in 𝓝 t, F t ≤ F s := by
    have ht (a : A) : ∀ᶠ s in 𝓝 t, F t a ≤ F s a := by
      have hc : Continuous (fun s : I => H (s,a)) :=
        H.continuous.comp (continuous_id.prodMk continuous_const)
      have hOpen : IsOpen (Ici (H (t,a))) :=
        IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici _)
      exact hc.continuousAt (hOpen.mem_nhds le_rfl)
    exact Filter.eventually_all.mpr ht
  let S : Set I := {t | Fence f (F t)}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [hnear t] with s hs
    exact (show Fence f (F t) from ht).trans (Fence.of_le hs)
  have hcopen : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [hnear t] with s hs
    exact fun hs' => ht ((show Fence f (F s) from hs').trans (Fence.of_le hs).symm)
  have h0 : F 0 = f := by ext x; exact H.apply_zero x
  have h1 : F 1 = g := by ext x; exact H.apply_one x
  have hS : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hcopen,hopen⟩
    ⟨0,by change Fence f (F 0); rw [h0]; exact Fence.refl _⟩
  have hh : (1 : I) ∈ S := by rw [hS]; trivial
  change Fence f (F 1) at hh
  simpa [h1] using hh

theorem fence_iff_homotopic [Finite A] {f g : A →o B} :
    Fence f g ↔ (asContinuous f).Homotopic (asContinuous g) :=
  ⟨Fence.homotopic, fence_of_homotopic⟩

end FiniteCircle
