import RationalCurves.FrameAtPoint
import MiyaokaMori.AlgebraicGeometry.Modules.Stacks0892_AmpleTensorGloballyGenerated

/-! Find an affine nonvanishing locus through every point, using
possibly different exponents for the different closed points. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open TopologicalSpace
variable {X : Scheme.{u}} [IsNoetherian X]

theorem closed_specialization (x : X) : ∃ y : X, x ⤳ y ∧ IsClosed {y} := by
  let S : Set (Closeds X) := {Z | ∃ y : X, x ⤳ y ∧ closure {y} = (Z : Set X)}
  have h : S.Nonempty := ⟨⟨closure {x},isClosed_closure⟩,x,specializes_rfl,rfl⟩
  let Z := wellFounded_lt.min S h
  obtain ⟨⟨y,hxy,hy⟩,hmin⟩ := show Minimal (· ∈ S) Z from WellFounded.minimal_wellFounded_lt_min h
  refine ⟨y,hxy,closure_eq_iff_isClosed.mp (Set.Subset.antisymm ?_ subset_closure)⟩
  intro z hz
  have hyz := specializes_iff_mem_closure.mpr hz
  have hzZ : (⟨closure {z},isClosed_closure⟩ : Closeds X) ≤ Z := by
    show closure {z} ⊆ (Z : Set X)
    rw [← hy]
    exact specializes_iff_closure_subset.mp hyz
  have hZ := hmin ⟨z,hxy.trans hyz,rfl⟩ hzZ
  have hzy : z ⤳ y := specializes_iff_closure_subset.mpr (by rw [hy]; exact hZ)
  exact (hzy.antisymm hyz).eq

theorem ample_from_points (A H : X.Modules) [A.IsLineBundle] [H.IsLineBundle]
    (hH : IsAmple H)
    (h : ∀ y : X, IsClosed {y} → ∃ m : ℕ, 0 < m ∧
      ∃ t : Γ(difference A H m,⊤), y ∈ (difference A H m).nonvanishingLocus t) :
    IsAmple A := by
  refine ⟨hH.1,fun x => ?_⟩
  obtain ⟨y,hxy,hc⟩ := closed_specialization x
  obtain ⟨m,hm,t,ht⟩ := h y hc
  obtain ⟨n,hn,σ,hσ,ha⟩ := hH.2 x
  obtain ⟨ρ,hρ⟩ := exists_section_nonvanishingLocus_tensor_eq_inf H (difference A H m) hn σ t
  let e := tensorPowMapIso (cancel H (tensorPow A m)) n ≪≫ tensorPowMulIso A m n
  refine ⟨m*n,Nat.mul_pos hm hn,e.hom.app ⊤ ρ,?_,?_⟩
  · rw [nonvanishingLocus_iso e ρ,hρ]
    exact ⟨hσ,hxy.mem_open ((difference A H m).nonvanishingLocus t).isOpen ht⟩
  · rw [nonvanishingLocus_iso e ρ,hρ]
    exact ha.inf_nonvanishingLocus _ t

end
end RationalCurves.Positivity
