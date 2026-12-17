import FanoThreefolds.NativeConnectedFamiliesCoverPencil
import FanoThreefolds.DoubleSolidConverse
import FanoThreefolds.DoubleSolidRecognition
import FanoThreefolds.PanelEGenusTwoSexticRecognition
import FanoThreefolds.PanelEGenusTwoSexticConstruction
import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorOneStepReduction

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra
open FanoThreefolds.PanelE (sexticLine sexticLineInvertible sexticPairing sexticPairing_surjective
  SexticDoubleCover sexticDoubleProjection sexticNativeAlgebra sexticEquation_ne_zero
  sexticBranchSmooth_of_nativeCoverSmooth genusTwoConstructionStatement_proved)
attribute [local instance] doubleSolidCyclicLineInvertible sexticLineInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff

namespace Covers
noncomputable section
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

abbrev quartic (F : polyGrading k 3 4) : SchemeOverField k :=
  ⟨QuarticDoubleCover F,quarticDoubleProjection F ≫ projToSpecCoeff k 3⟩

abbrev sextic (F : polyGrading k 3 6) : SchemeOverField k :=
  ⟨SexticDoubleCover F,sexticDoubleProjection F ≫ projToSpecCoeff k 3⟩

private theorem quartic_fano (F : polyGrading k 3 4) (nz : F.val ≠ 0)
    (branch : IsSmoothQuarticBranch F) : FanoMember (quartic F) := by
  obtain ⟨_,_,_,_,_,v,sm,_,hd,_,_,_,_,_,_,_,amp,_⟩ :=
    smoothQuarticDoubleSolidStatement_proved k F nz branch
  exact ⟨v,sm,hd,amp⟩

private theorem sextic_fano (F : polyGrading k 3 6) (nz : F.val ≠ 0)
    (branch : PanelE.IsSmoothSexticBranch F) : FanoMember (sextic F) := by
  obtain ⟨_,_,_,_,_,v,sm,_,hd,_,_,_,_,_,_,_,amp,_⟩ :=
    genusTwoConstructionStatement_proved k F nz branch
  exact ⟨v,sm,hd,amp⟩

/-- Every pairing on the square of O(-2) comes from a quartic. A zero
quartic is ruled out by the odd summand on the reduced total fibre. -/
theorem good_quartic (σ : Pair (doubleSolidTwist k (-2)))
    (sm : Smooth (modelOver (projToSpecCoeff k 3) (doubleSolidTwist k (-2)) σ).map) :
    FanoMember (modelOver (projToSpecCoeff k 3) (doubleSolidTwist k (-2)) σ) := by
  obtain ⟨F,rfl⟩ := doubleSolidQuarticPairing_surjective k σ
  let p := quarticDoubleProjection F ≫ projToSpecCoeff k 3
  letI : Smooth p := sm
  letI : IsReduced (QuarticDoubleCover F) :=
    Stacks.SectionsVanishingOnSubscheme.isReduced_of_smooth_over_field k p
  have nz := doubleSolid_equation_ne_zero (quarticDoubleProjection F) F
    (quarticDoubleProjection_hasAlgebra F)
  exact quartic_fano F nz (doubleSolid_branch_smooth_of_smooth F nz sm)

/-- The identical argument with O(-3) recovers a nonzero sextic and its
actual branch scheme, even at unmarked parameters. -/
theorem good_sextic (σ : Pair (sexticLine k))
    (sm : Smooth (modelOver (projToSpecCoeff k 3) (sexticLine k) σ).map) :
    FanoMember (modelOver (projToSpecCoeff k 3) (sexticLine k) σ) := by
  obtain ⟨F,rfl⟩ := sexticPairing_surjective k σ
  let p := sexticDoubleProjection F ≫ projToSpecCoeff k 3
  letI : Smooth p := sm
  letI : IsReduced (SexticDoubleCover F) :=
    Stacks.SectionsVanishingOnSubscheme.isReduced_of_smooth_over_field k p
  have nz := sexticEquation_ne_zero (sexticDoubleProjection F) F (sexticNativeAlgebra F)
  exact sextic_fano F nz (sexticBranchSmooth_of_nativeCoverSmooth F nz sm)

private theorem smooth_member {W : SchemeOverField k} (h : FanoMember W) : Smooth W.map := by
  obtain ⟨_,sm,_⟩ := h
  exact sm

theorem compare_quartic (X Z : SchemeOverField k) (hx : DegreeTwo X) (hz : DegreeTwo Z) :
    DeformationEquivalent X Z := by
  obtain ⟨F,nf,sf,e⟩ := hx
  obtain ⟨G,ng,sg,i⟩ := hz
  apply (deformation_iso_compatibility X (quartic F) Z (quartic G) e i).2
  exact Covers.compare (projToSpecCoeff k 3) (doubleSolidTwist k (-2))
    (doubleSolidQuarticPairing F) (doubleSolidQuarticPairing G) good_quartic
    (smooth_member (quartic_fano F nf sf)) (smooth_member (quartic_fano G ng sg))

theorem compare_sextic (X Z : SchemeOverField k) (hx : GenusTwo X) (hz : GenusTwo Z) :
    DeformationEquivalent X Z := by
  obtain ⟨F,nf,sf,e⟩ := hx
  obtain ⟨G,ng,sg,i⟩ := hz
  apply (deformation_iso_compatibility X (sextic F) Z (sextic G) e i).2
  exact Covers.compare (projToSpecCoeff k 3) (sexticLine k)
    (sexticPairing F) (sexticPairing G) good_sextic
    (smooth_member (sextic_fano F nf sf)) (smooth_member (sextic_fano G ng sg))

end
end Covers
end FanoThreefolds.PanelF.ConnectedFamilies
