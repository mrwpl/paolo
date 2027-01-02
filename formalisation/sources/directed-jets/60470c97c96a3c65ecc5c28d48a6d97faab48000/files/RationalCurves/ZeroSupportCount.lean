import RationalCurves.PointSectionGrowth

/-! On zero-dimensional support the dimension is the sum of lengths
for large twists. This includes sheaves with nilpotent action. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open scoped AlgebraicGeometry
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]

open MiyaokaMori.CoherentDevissage
variable [IsAlgClosed K] [IsNoetherian X] (hp : IsProjectiveOver K X)
  (T : X.Modules) [T.IsLineBundle] (ht : IsAmple T)

theorem height_zero {A : Set X} (hA : IsClosed A)
    (ha : topologicalKrullDim A ≤ 0) (x : X) (hx : x ∈ A) :
    topologicalKrullDim (closure {x} : Set X) = ((0 : ℕ) : WithBot ℕ∞) := by
  have h := (topologicalKrullDim_mono
    (hA.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hx))).trans ha
  have h0 : topologicalKrullDim (closure {x} : Set X) ≤ ((0 : ℕ) : WithBot ℕ∞) := h
  obtain ⟨e,he,h⟩ := finite_support_dim (T := closure {x}) ⟨x,subset_closure (Set.mem_singleton x)⟩ h0
  exact Nat.eq_zero_of_le_zero he ▸ h

include hp ht in
theorem zero_sum {A : Set X} (hA : IsClosed A) (ha : topologicalKrullDim A ≤ 0)
    (s : Finset X) (hs : ∀ x, x ∈ s ↔ x ∈ A) (F : X.Modules) [F.IsCoherent] (hf : F.support ⊆ A) :
    sizes K T F = fixed (∑ x ∈ s, (mult F x : ℤ)) := by
  have he : Adds A (sizes K T) := fun S hS h₁ h₂ _ _ _ _ => sizes_add K hp T ht hS
  have ld : ∀ G : X.Modules, G.IsCoherent → G.support ⊆ A → Below 0 G → sizes K T G = 0 := by
    intro G hG hg hl
    apply sizes_zero
    refine isZero_of_support_eq_empty _ (Set.eq_empty_of_forall_notMem fun x h => ?_)
    exact hl x h (height_zero hA ha x (hg h))
  have h0 : topologicalKrullDim A ≤ ((0 : ℕ) : WithBot ℕ∞) := ha
  rw [component_sum hA h0 s (fun x => (hs x).trans
    ⟨fun hx => ⟨hx,height_zero hA ha x hx⟩,And.left⟩) (sizes K T) he ld F hf,map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [sizes_closed_point K hp T x (height_zero hA ha x ((hs x).mp hx)),← map_nsmul]
  simp

end
end RationalCurves.Positivity
