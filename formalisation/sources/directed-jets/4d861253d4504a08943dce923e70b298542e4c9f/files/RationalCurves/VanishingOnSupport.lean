import RationalCurves.RaiseTwist

/-! Induction through the integral closed supports actually needed in
mixed vanishing. The ambient space stays fixed for termination. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

open TopologicalSpace

theorem range_closure {Z : Scheme.{u}} (z : Z) :
    Set.range (Z.pointClosureι z) = closure {z} := by
  let T : Closeds Z := ⟨closure {z},isClosed_closure⟩
  exact (Scheme.IdealSheafData.range_subschemeι (Scheme.IdealSheafData.vanishingIdeal T)).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal T)

theorem induction_integral (P : Scheme.{u} → Prop)
    (step : ∀ Y : Scheme.{u}, ∀ [IsIntegral Y],
      (∀ y : Y, genericPoint Y ∉ closure {y} → P (Y.pointClosure y)) → P Y)
    (X : Scheme.{u}) [IsNoetherian X] [IsIntegral X] : P X := by
  suffices h : ∀ Z : Closeds X, ∀ Y : Scheme.{u}, ∀ [IsIntegral Y],
      ∀ i : Y ⟶ X, ∀ [IsClosedImmersion i], Set.range i ⊆ (Z : Set X) → P Y from
    h ⊤ X (𝟙 X) (Set.subset_univ _)
  intro Z
  refine WellFounded.induction (C := fun Z : Closeds X =>
    ∀ Y : Scheme.{u}, ∀ [IsIntegral Y], ∀ i : Y ⟶ X,
      ∀ [IsClosedImmersion i], Set.range i ⊆ (Z : Set X) → P Y)
      (wellFounded_lt (α := Closeds X)) Z ?_
  intro T ih Y _ i _ hi
  apply step Y
  intro y hy
  let j := Y.pointClosureι y ≫ i
  have hj : IsClosedImmersion j := by unfold j; infer_instance
  let S : Closeds X := ⟨Set.range j,j.isClosedEmbedding.isClosed_range⟩
  have hs : S ≤ T := by
    rintro _ ⟨z,rfl⟩
    exact hi ⟨Y.pointClosureι y z,rfl⟩
  have hs' : S < T := by
    refine lt_of_le_not_ge hs (fun e => ?_)
    obtain ⟨z,hz⟩ := show i (genericPoint Y) ∈ Set.range j from e (hi (Set.mem_range_self _))
    apply hy
    rw [← range_closure]
    exact ⟨z,i.isClosedEmbedding.injective hz⟩
  exact ih S hs' _ j Set.Subset.rfl

end
end RationalCurves.Positivity
