import DelPezzo.CubicLinesProposal

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.CubicLines

/-- Ideal containment expresses the existence of a factorisation of the actual
embedded closed subscheme through the given closed immersion. -/
theorem contained_iff_factors {P X : Scheme.{u}} (j : X ⟶ P) [IsClosedImmersion j]
    (L : P.IdealSheafData) : j.ker ≤ L ↔ ∃ l : L.subscheme ⟶ X, l ≫ j = L.subschemeι := by
  constructor
  · intro h
    have hz : j.ker ≤ L.subschemeι.ker := by rwa [Scheme.IdealSheafData.ker_subschemeι]
    exact ⟨IsClosedImmersion.lift j L.subschemeι hz, IsClosedImmersion.lift_fac _ _ _⟩
  · rintro ⟨l, hl⟩
    have h := Scheme.Hom.le_ker_comp l j
    rwa [hl, Scheme.IdealSheafData.ker_subschemeι] at h

/-- A smooth closed presentation of the cubic gives smoothness of its literal
zero scheme by an isomorphism over the given projective space. -/
theorem smooth_zeroScheme_of_presentation {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion j] (F : polyGrading k 3 3)
    (hj : j.ker = equationIdeal k F) (hs : Smooth (j ≫ projToSpecCoeff k 3)) :
    Smooth ((equationIdeal k F).subschemeι ≫ projToSpecCoeff k 3) := by
  let J := equationIdeal k F
  have he : j.ker = J.subschemeι.ker := hj.trans (Scheme.IdealSheafData.ker_subschemeι J).symm
  let g := IsClosedImmersion.lift j J.subschemeι he.le
  letI : IsIso g := IsClosedImmersion.isIso_lift j J.subschemeι he
  letI : Smooth (j ≫ projToSpecCoeff k 3) := hs
  have triangle : g ≫ j = J.subschemeι := IsClosedImmersion.lift_fac _ _ _
  change Smooth (J.subschemeι ≫ projToSpecCoeff k 3)
  rw [← triangle, Category.assoc]
  infer_instance

end DelPezzo.CubicLines
