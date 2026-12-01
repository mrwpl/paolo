import Negativity.NormalizationFiniteChartClosureEquiv
import Negativity.DegreeSemanticBranchLocalIso

/-! The actual stalk at a point of an affine open is the localization
of that open's section ring at the corresponding geometric prime. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

noncomputable def affineOpenStalkAtPrimeEquiv
    (X : Scheme.{u}) (U : X.Opens) (hU : IsAffineOpen U) (x : U) :
    let A := Γ(X, U)
    let p := (hU.primeIdealOf x).asIdeal
    letI : Algebra A (X.presheaf.stalk x.1) :=
      X.presheaf.algebra_section_stalk x
    (X.presheaf.stalk x.1) ≃ₐ[A] Localization.AtPrime p := by
  let A := Γ(X, U)
  let p := (hU.primeIdealOf x).asIdeal
  letI : Algebra A (X.presheaf.stalk x.1) :=
    X.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime (X.presheaf.stalk x.1) p :=
    hU.isLocalization_stalk x
  exact IsLocalization.algEquiv p.primeCompl _ _

end Negativity
