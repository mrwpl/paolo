import FanoThreefolds.LowGenusCutEuler

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelG.RegularCut
universe u

namespace FanoThreefolds.PanelE.LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}

/-- An inclusion in a projective subscheme with the same high-twist Euler
characteristics identifies its entire ideal sheaf. The containing subscheme
may have several components or nilpotents. -/
theorem ideal_eq_of_projectiveCutEuler (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))
    [IsClosedImmersion j] (D : (AlgebraicGeometry.Proj (polyGrading k N)).IdealSheafData)
    (inc : D ≤ j.ker) (eq : ∀ n : ℕ, 4 ≤ n →
      projectiveCutEuler D.subschemeι (n:ℤ) = projectiveCutEuler j (n:ℤ)) : j.ker = D := by
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  let i := D.subschemeι
  let p := i ≫ projToSpecCoeff k N
  let g := IsClosedImmersion.lift i j (D.ker_subschemeι.le.trans inc)
  have triangle : g ≫ i = j := IsClosedImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (g ≫ i) := triangle.symm ▸ (inferInstance : IsClosedImmersion j)
  letI : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g i
  let L := cutTwist i 1
  have ample : Scheme.Modules.IsAmple D.subscheme L :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i (twistingSheaf (polyGrading k N) 1)
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k N))
  letI : IsIso g := by
    apply quadrics_closedImmersion_isIso_of_twistEuler p g L ample
    intro n hn
    let E := Stacks.Ample.tensorPowModule D.subscheme L (n : ℤ)
    letI : E.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p E
    letI : (cutTwist i (n:ℤ)).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p _
    letI : (cutTwist j (n:ℤ)).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (j ≫ projToSpecCoeff k N) _
    letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback g).obj E) :=
      isInvertible_pullbackObj g E
    letI : ((Scheme.Modules.pullback g).obj E).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (g ≫ p) _
    let ei : cutTwist i (n:ℤ) ≅ E := projectiveCutPower i L (Iso.refl _) _
    let ex : (Scheme.Modules.pullback g).obj E ≅ cutTwist j (n:ℤ) :=
      (Scheme.Modules.pullback g).mapIso ei.symm ≪≫
        (Scheme.Modules.pullbackComp g i).app (twistingSheaf (polyGrading k N) (n:ℤ)) ≪≫
        eqToIso (congrArg (fun z => cutTwist z (n:ℤ)) triangle)
    have w : eulerCharacteristic k p E = projectiveCutEuler i (n:ℤ) :=
      (eulerCharacteristic_eq_of_iso k p ei).symm
    have x : eulerCharacteristic k (g ≫ p) ((Scheme.Modules.pullback g).obj E) = projectiveCutEuler j (n:ℤ) :=
      (eulerCharacteristic_eq_of_iso k (g ≫ p) ex).trans
        (quadrics_euler_congr_map (show g ≫ p = j ≫ projToSpecCoeff k N by
          simp only [p, ← Category.assoc, triangle]) (cutTwist j (n:ℤ)))
    exact w.trans ((eq n hn).trans x.symm)
  exact (congrArg Scheme.Hom.ker triangle).symm.trans ((Scheme.Hom.ker_comp_of_isIso g i).trans D.ker_subschemeι)

end FanoThreefolds.PanelE.LowGenus
