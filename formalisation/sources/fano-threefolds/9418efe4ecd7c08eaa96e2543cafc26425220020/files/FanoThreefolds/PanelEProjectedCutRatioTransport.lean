import FanoThreefolds.PanelEProjectedCutRatioField
import FanoThreefolds.PanelEProjectionChart
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import FanoThreefolds.PanelEProjectionCoefficients


open AlgebraicGeometry CategoryTheory

universe u v

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] projected_nonempty_top

private theorem projected_dominant_top_germ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (b : Γ(Y,⊤)) :
    dominantFunctionFieldMap f (Y.germToFunctionField ⊤ b) =
      X.germToFunctionField ⊤ (f.appTop b) := by
  have h := dominantFunctionFieldMap_germToFunctionField_of_mem f (genericPoint X)
    ⊤ trivial ⊤ trivial le_rfl b
  have top (hle : ⊤ ≤ f ⁻¹ᵁ ⊤) : f.appLE ⊤ ⊤ hle = f.appTop := f.appLE_eq_app
  rw [top] at h
  exact h

private theorem projected_direction_trdeg_map {k L M : Type u}
    [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
    (f : L →ₐ[k] M) {ι : Type v} (a : ι → L) (o : ι) :
    Algebra.trdeg k (directionField k a o) = Algebra.trdeg k (directionField k (f ∘ a) o) := by
  let D := directionField k a o
  have e : D.map f = directionField k (f ∘ a) o := by
    change (IntermediateField.adjoin k _).map f = IntermediateField.adjoin k _
    rw [IntermediateField.adjoin_map,← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext fun i => map_div₀ f (a i) (a o))
  rw [← e]
  exact (IntermediateField.equivMap D f).trdeg_eq

/-- Restricting to a nonempty open, or pulling back under any dominant
morphism, preserves the transcendence degree of the field of directions
of the given chart functions. Both scalar actions are the original ones. -/
theorem projected_direction_trdeg_pullback {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) (s : X ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f]
    (triangle : f ≫ p = s) (U : Y.Opens) [Nonempty U]
    (W : X.Opens) [hw : Nonempty W] (h : W ≤ f ⁻¹ᵁ U) {ι : Type v}
    (a : ι → Γ(Y,U)) (o : ι) :
    letI := (projectedGenericCoefficients p).toAlgebra
    letI := (projectedGenericCoefficients s).toAlgebra
    Algebra.trdeg k (directionField k (fun i => Y.germToFunctionField U (a i)) o) =
      Algebra.trdeg k (directionField k (fun i => X.germToFunctionField W (f.appLE U W h (a i))) o) := by
  classical
  subst s
  letI := (projectedGenericCoefficients p).toAlgebra
  letI := (projectedGenericCoefficients (f ≫ p)).toAlgebra
  let F : Y.functionField →ₐ[k] X.functionField :=
    { dominantFunctionFieldMap f with
      commutes' := fun c => by
        change dominantFunctionFieldMap f (Y.germToFunctionField ⊤
          (p.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) =
          X.germToFunctionField ⊤ ((f ≫ p).appTop ((Scheme.ΓSpecIso (.of k)).inv c))
        simp only [Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply]
        exact projected_dominant_top_germ f _ }
  let a' := fun i => Y.germToFunctionField U (a i)
  let c := Classical.choice hw
  have e : F ∘ a' = fun i => X.germToFunctionField W (f.appLE U W h (a i)) := by
    funext i
    exact dominantFunctionFieldMap_germToFunctionField_of_mem f c.val U (h c.property)
      W c.property h (a i)
  have t := projected_direction_trdeg_map F a' o
  rw [e] at t
  exact t

/-- The scalar structure used in the finite-normal chart theorem is exactly
the ground-field structure of the source's function field. -/
theorem projected_chart_coefficients_eq {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (p : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) [IsDominant f] (U : Y.Opens) [hu : Nonempty U] :
    ((dominantFunctionFieldMap f).comp (Y.germToFunctionField U).hom).comp
      (projectionChartCoefficients p U).hom = projectedGenericCoefficients (f ≫ p) := by
  ext c
  have hy : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hu)
  let t := p.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
  have he : Y.germToFunctionField U (projectionChartCoefficients p U c) =
      Y.germToFunctionField ⊤ t :=
    Y.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) (genericPoint Y) hy t
  change dominantFunctionFieldMap f (Y.germToFunctionField U (projectionChartCoefficients p U c)) =
    X.germToFunctionField ⊤ ((f ≫ p).appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  rw [he,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply]
  exact projected_dominant_top_germ f t

end FanoThreefolds.PanelE
