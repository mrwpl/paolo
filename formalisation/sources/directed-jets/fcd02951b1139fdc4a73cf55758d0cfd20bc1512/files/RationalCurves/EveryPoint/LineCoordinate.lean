import RationalCurves.EveryPoint.Ruled
import MiyaokaMori.AlgebraicGeometry.Modules.TotalSpace.TotalSpaceSectionsRingEquivMvPolynomial
import MiyaokaMori.AlgebraicGeometry.Modules.Algebra.RelativeSpecStructureIso
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackUnit
import MiyaokaMori.Paper.S4Completion.ZeroSectionTotalSpaceInclOSection
import Mathlib.Algebra.MvPolynomial.Equiv

/-! An actual affine coordinate on the standard line in the trivial
projective bundle. On a base affine the relative Spec algebra is
a polynomial ring with pullback equal to the constant inclusion. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
open Scheme.Modules CategoryTheory.Limits

variable {K : Type u} [Field K] (B : SmoothProjectiveCurve K)

abbrev lineSpace := Scheme.totalSpace (trivialLine B).toModules
abbrev lineIn := ruledSurface.totalSpaceIncl (trivialLine B)
abbrev lineZero : B.carrier ⟶ (lineSpace B).left := Scheme.zeroSection (trivialLine B).toModules

theorem line_coordinate (U : B.carrier.affineOpens) :
    ∃ e : Γ((lineSpace B).left,(lineSpace B).hom ⁻¹ᵁ U.1) ≃+* Polynomial Γ(B.carrier,U.1),
      ∀ a : Γ(B.carrier,U.1), e ((lineSpace B).hom.app U.1 a) = Polynomial.C a := by
  let V := (trivialLine B).toModules
  let I := PUnit.{u+1}
  let i : (Scheme.Modules.pullback U.1.ι).obj V ≅
      SheafOfModules.free (R := U.1.toScheme.ringCatSheaf) I :=
    pullbackUnitIso U.1.ι ≪≫ (coproductUniqueIso
      (fun _ : I => SheafOfModules.unit U.1.toScheme.ringCatSheaf)).symm
  obtain ⟨φ,hφ⟩ := Scheme.totalSpace_exists_sectionsRing_ringEquiv_mvPolynomial V U I i
  let A := (symGradedAlgebra (Scheme.Modules.dual V)).total
  let ψ := (Scheme.relativeSpec.sectionsIso A U).commRingCatIsoToRingEquiv
  let e := MvPolynomial.uniqueAlgEquiv Γ(B.carrier,U.1) I
  refine ⟨ψ.symm.trans (φ.trans e.toRingEquiv),fun a => ?_⟩
  have h : (lineSpace B).hom.app U.1 a = ψ (A.sectionsUnit U.1 a) :=
    (ConcreteCategory.congr_hom
      (Scheme.relativeSpec.sectionsUnit_comp_sectionsToFunctions A U) a).symm
  change e (φ (ψ.symm _)) = _
  rw [h,RingEquiv.symm_apply_apply,hφ]
  exact e.commutes a

end
end RationalCurves.EveryPoint
