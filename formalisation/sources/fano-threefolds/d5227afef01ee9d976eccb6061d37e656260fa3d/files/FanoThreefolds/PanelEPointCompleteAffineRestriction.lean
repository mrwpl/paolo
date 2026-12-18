import FanoThreefolds.PanelEPointCompleteAffineEvaluation

noncomputable section

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelE.PointCover
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} {Y : Scheme.{v}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))

/-- The scalar-one part of the complete-section comparison at the level of genuine
affine evaluations, using the restriction square of the supplied global equivalence. -/
theorem completeAffineEvaluation_one_of_restriction
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
    (ft : (openCoeffHom s U).hom.FiniteType) (e : openRingChange s t U V)
    (E : K ⊗[k] ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s))) ≃ₗ[K]
      ↑(globalSectionsOverField K t (sheafDual (canonicalBundle t))))
    (p : K ⊗[k] Sec s (sheafDual (canonicalBundle s)) U ≃ₗ[K] Sec t (sheafDual (canonicalBundle t)) V)
    (chartEq : p = localChange s t hU hV ft e)
    (restriction : ∀ x : ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s))),
      sectionsOverFieldRestrict K t (sheafDual (canonicalBundle t)) (le_top : V ≤ ⊤) (E (1 ⊗ₜ[k] x)) =
        p (1 ⊗ₜ[k] sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) (le_top : U ≤ ⊤) x))
    (x : ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s)))) :
    letI := (openCoeffHom s U).hom.toAlgebra
    letI := (openCoeffHom t V).hom.toAlgebra
    completeAffineEvaluation t V hV (E (1 ⊗ₜ[k] x)) =
      CoefficientChange.onDual e (completeAffineEvaluation s U hU x) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom t V).hom.toAlgebra
  let A := sheafDual (canonicalBundle s)
  let B := sheafDual (canonicalBundle t)
  let z : Sec s A U := sectionsOverFieldRestrict k s A (le_top : U ≤ ⊤) x
  let y : Sec t B V := sectionsOverFieldRestrict K t B (le_top : V ≤ ⊤) (E (1 ⊗ₜ[k] x))
  let upper : Sec t B V → CoefficientChange.DualThree K Γ(Y,V) := fun b => fieldDualChart t V hV b
  have atUpper : completeAffineEvaluation t V hV (E (1 ⊗ₜ[k] x)) = upper y :=
    completeAffineEvaluation_eq_field t V hV (E (1 ⊗ₜ[k] x))
  have atChart : y = localChange s t hU hV ft e (1 ⊗ₜ[k] z) :=
    (restriction x).trans (DFunLike.congr_fun chartEq (1 ⊗ₜ[k] z))
  have natural : upper (localChange s t hU hV ft e (1 ⊗ₜ[k] z)) =
      CoefficientChange.onDual e (fieldDualChart s U hU z) := localChange_one s t hU hV ft e z
  have atLower : fieldDualChart s U hU z = completeAffineEvaluation s U hU x :=
    (completeAffineEvaluation_eq_field s U hU x).symm
  exact Eq.trans atUpper (Eq.trans (congrArg upper atChart)
    (Eq.trans natural (congrArg (fun q : CoefficientChange.DualThree k Γ(X,U) => CoefficientChange.onDual e q) atLower)))

end FanoThreefolds.PanelE.PointProjAtlas
