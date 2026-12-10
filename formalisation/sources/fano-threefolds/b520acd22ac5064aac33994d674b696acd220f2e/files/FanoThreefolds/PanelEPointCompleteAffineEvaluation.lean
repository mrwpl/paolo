import FanoThreefolds.PanelEPointProjAtlasBaseIdeal
import FanoThreefolds.PanelEPointProjAtlasGlobalLocal

noncomputable section

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelE.PointCover

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- Restrict every global anticanonical section to the affine open and express
it as a functional on relative three-forms over that open. -/
def completeAffineEvaluation (U : X.Opens) (hU : IsAffineOpen U) :
    letI := (openCoeffHom s U).hom.toAlgebra
    ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s))) →ₗ[k]
      CoefficientChange.DualThree k Γ(X,U) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  exact (fieldDualChart s U hU).toLinearMap.comp
    (sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) (le_top : U ≤ ⊤))

theorem completeAffineEvaluation_eq_field (U : X.Opens) (hU : IsAffineOpen U)
    (x : ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s)))) :
    letI := (openCoeffHom s U).hom.toAlgebra
    completeAffineEvaluation s U hU x = fieldDualChart s U hU
      (sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) (le_top : U ≤ ⊤) x) := rfl

theorem completeAffineEvaluation_apply (U : X.Opens) (hU : IsAffineOpen U)
    (x : ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s)))) (w : openThreeForms s U) :
    letI := (openCoeffHom s U).hom.toAlgebra
    completeAffineEvaluation s U hU x w = actualDualCoordinates s U hU
      (sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) (le_top : U ≤ ⊤) x) w := rfl

/-- Test inclusion of the whole base ideal on this affine open using the actual complete linear system. -/
theorem completeAffineBase_le_iff (U : X.Opens) (hU : IsAffineOpen U)
    [Stacks.Ample.IsInvertibleModule X (canonicalBundle s)]
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (J : Ideal Γ(X,U)) :
    letI := (openCoeffHom s U).hom.toAlgebra
    (fixedCompleteBaseIdeal (sheafDual (canonicalBundle s))).ideal ⟨U,hU⟩ ≤ J ↔
      ∀ (x : ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s)))) (w : openThreeForms s U),
        completeAffineEvaluation s U hU x w ∈ J := by
  letI := (openCoeffHom s U).hom.toAlgebra
  have test := canonicalBase_affine_le_iff s U hU J
  constructor
  · intro incl x w
    exact (completeAffineEvaluation_apply s U hU x w).symm ▸ (test.mp incl x w)
  · intro vals
    apply test.mpr
    intro x w
    exact (completeAffineEvaluation_apply s U hU x w) ▸ (vals x w)

end FanoThreefolds.PanelE.PointProjAtlas
