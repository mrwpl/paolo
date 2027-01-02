import RationalCurves.NonconstantParameter

/-! The nonconstant K-morphism with its polynomial chart and centre. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data AffinePoint Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}


variable (A : d.Chart n r)

theorem projected_expanded [IsProper (overField K X)] (b : ℕ) (x : X) (h : A.Through b x) :
    ∃ (φ : ProjectiveLine K ⟶ X) (u : Spec (CommRingCat.of K) ⟶ ProjectiveLine K),
      (φ ≫ X ↘ Spec (CommRingCat.of K) = ProjectiveLine K ↘ Spec (CommRingCat.of K)) ∧
      (∀ t, φ (u t) = x) ∧ (∃ a b, φ a ≠ φ b) ∧
      ∃ T : A.Parametrization, T.φ = φ ∧
      (Extension.inclusion T.p ≫ φ = point A.target_affine T.pull) ∧
      (∀ j, algebraMap (Polynomial K) (Localization.Away T.p) (T.Q j) =
        algebraMap (Polynomial K) (Localization.Away T.p) (T.Q A.l) * T.pull (A.ratioOn j)) ∧
      ∃ j, ∀ c : K, T.pull (A.ratioOn j) ≠ scalars T.p c := by
  obtain ⟨T,_,hT⟩ := A.projectivize b x h
  exact ⟨T.φ,T.o ≫ Extension.inclusion T.p,T.base_eq,hT,T.moves,T,rfl,T.diagram,T.fraction,T.pull_varies⟩

#check projected_expanded
#check Chart.projectivize
#check Chart.Parametrization.moves
#print axioms Cone.Data.Chart.parameter_over
#print axioms Cone.Data.Chart.projectivize
#print axioms Cone.Data.Chart.target
#print axioms Cone.Data.Chart.target_affine
#print axioms Cone.Data.Chart.ratioOn
#print axioms Cone.Data.Chart.second
#print axioms Cone.Data.Chart.second_scalar
#print axioms Cone.Data.Chart.cross
#print axioms Cone.Data.Chart.Parametrization.pull
#print axioms Cone.Data.Chart.Parametrization.diagram
#print axioms Cone.Data.Chart.Parametrization.base_map
#print axioms Cone.Data.Chart.Parametrization.pull_field
#print axioms Cone.Data.Chart.Parametrization.fraction
#print axioms Cone.Data.Chart.Parametrization.pull_varies
#print axioms Cone.Data.Chart.Parametrization.retraction
#print axioms Cone.Data.Chart.Parametrization.moves
#print axioms projected_expanded
end
end RationalCurves
