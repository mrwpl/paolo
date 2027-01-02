import RationalCurves.JetAlgebra.SeedValueRead
import RationalCurves.JetAlgebra.TotalSpaceScaleFunctions

/-! Actual frame expansion of the pulled-back seed sections. The coefficient
is the augmentation value already used by the affine radial quotient. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullSeedCoordinate_frame (j : Fin ((fullJetData X).N+1)) :
    (fullCurveLine X C f).res le_top (fullSeedCoordinate X C f j) =
      fullCurveSeedValues X C f U V hf ha j •
        pullbackSectionsOn f (fullConeLine X) U.1 V.1 hf a := by
  let A := fullConeLine X
  let L : C.toScheme.Modules := fullCurveLine X C f
  let m := fullSeedToTotal X C f
  let πt := (Cone.tot A (fullJetData X).N).hom
  let χ := Scheme.totalSpace.coordinateFunction A ((fullJetData X).N+1) j U.1 ha.dualSec
  let τ : Γ(L,f ⁻¹ᵁ U.1) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A).app U.1 a
  have ht := Scheme.totalSpace.preimage_le_of_over (pow A ((fullJetData X).N+1))
    (Over.mk f) m U.1
  have h := Scheme.totalSpace.totalSpaceHomEquiv_coordinate_res_eq_smul A
    ((fullJetData X).N+1) (Over.mk f) m j U.1 ha
  change L.res le_top (Cone.entry A f m j) =
    (m.left.appLE (πt ⁻¹ᵁ U.1) (f ⁻¹ᵁ U.1) ht).hom χ •
      τ at h
  rw [fullSeedToTotal_entry] at h
  have e := congrArg (fun z : Γ(L,f ⁻¹ᵁ U.1) => L.res hf z) h
  rw [res_res, res_smul] at e
  have ec := appLE_restrict_apply m.left (πt ⁻¹ᵁ U.1) (f ⁻¹ᵁ U.1) V.1 ht hf χ
  have es := fullCurveSeedValues_total X C f U V hf ha j (hf.trans ht)
  change fullCurveSeedValues X C f U V hf ha j =
    (m.left.appLE (πt ⁻¹ᵁ U.1) V.1 (hf.trans ht)).hom χ at es
  erw [ec, ← es] at e
  exact e

end
end RationalCurves.JetAlgebra
