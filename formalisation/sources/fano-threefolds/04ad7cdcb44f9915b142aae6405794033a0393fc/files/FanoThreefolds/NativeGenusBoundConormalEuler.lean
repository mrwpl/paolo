import FanoThreefolds.PanelGRankOneTarget
import FanoThreefolds.PanelGRegularCutAdjunction
import FanoThreefolds.PanelEPointResiduals
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.DualizingDegree
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafSmoothCurve
import StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.Unconditional
import StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.Symmetry
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
import StacksFrontier.AlgebraicGeometry.ModuleLimits.Invertible
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RiemannRochFull

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

@[instance_reducible] noncomputable local instance conormalEulerTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {C X : Scheme.{u}}

private theorem invertible_tensor (A B : C.Modules)
    [a : Stacks.Ample.IsInvertibleModule C A] [b : Stacks.Ample.IsInvertibleModule C B] :
    Stacks.Ample.IsInvertibleModule C (A ⊗ B) := by
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 A :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ a
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 B :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ b
  exact (Stacks.SheafOfModules.isInvertible_tensorSheaf C.presheaf C.ringCatSheaf.2 A B).toAlgebraicGeometry

private theorem degree_sum (p : C ⟶ Spec (.of k)) [IsProper p] (d : topologicalKrullDim C ≤ 1)
    (L D W : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    [Stacks.Ample.IsInvertibleModule C D] [Stacks.Ample.IsInvertibleModule C W]
    (prod : L ⊗ (D ⊗ W) ≅ 𝟙_ C.Modules) :
    invertibleCurveDegree k p d L + (invertibleCurveDegree k p d D + invertibleCurveDegree k p d W) = 0 := by
  letI := invertible_tensor D W
  letI := invertible_tensor L (D ⊗ W)
  have first : invertibleCurveDegree k p d (D ⊗ W) =
      invertibleCurveDegree k p d D + invertibleCurveDegree k p d W :=
    invertibleCurveDegree_tensorSheaf_eq_add k p d D W
  have second : invertibleCurveDegree k p d (L ⊗ (D ⊗ W)) =
      invertibleCurveDegree k p d L + invertibleCurveDegree k p d (D ⊗ W) :=
    invertibleCurveDegree_tensorSheaf_eq_add k p d L (D ⊗ W)
  rw [← first,← second]
  exact invertibleCurveDegree_eq_zero_of_iso_unit k p d _ prod

private theorem canonical_degree [IsAlgClosed k] [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    (d : topologicalKrullDim C ≤ 1) :
    let W := Scheme.Hom.relativeDifferentialForms p 1
    letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms p 1
    invertibleCurveDegree k p d W = 2 * (genus p : ℤ) - 2 := by
  let W := Scheme.Hom.relativeDifferentialForms p 1
  letI : Stacks.Ample.IsInvertibleModule C W :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms p 1
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k p
  obtain ⟨dual⟩ := Stacks.Duality.nonempty_dualizingSheafOverField_iso_relativeDifferentials p
  let e : W ≅ Stacks.Duality.dualizingSheafOverField p :=
    Scheme.Modules.exteriorPowerOneIsoSelf p.relativeDifferentials ≪≫ dual.symm
  letI : Stacks.Ample.IsInvertibleModule C (Stacks.Duality.dualizingSheafOverField p) :=
    Stacks.UFDExtensionGlobal.isInvertible_of_iso e inferInstance
  exact (invertibleCurveDegree_eq_of_iso k p d e).trans
    (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k p d)

private theorem rank_two_euler [IsAlgClosed k] [IsIntegral C] (p : C ⟶ Spec (.of k))
    [IsProper p] [IsCurve k p] (d : topologicalKrullDim C ≤ 1) (one : genus p = 1)
    (E T : C.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]
    [Stacks.Ample.IsInvertibleModule C T] (zero : invertibleCurveDegree k p d T = 0)
    (coh : (E ⊗ T : C.Modules).IsCoherent) :
    @eulerCharacteristic k _ C p _ (E ⊗ T) coh = curveDegree k p d E 2 := by
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k p
  letI : T.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p T
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} T 1 :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible C T
  have rank := Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank T 1 (genericPoint C)
  have chi := eulerCharacteristic_eq_invertibleCurveDegree_add_one_sub_genus k p d T
  have eq := eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add k p E 2 T coh
  rw [rank,chi,zero,one] at eq
  simp only [Nat.cast_one,one_mul,zero_add,sub_self,mul_zero,add_zero] at eq
  exact eq

set_option maxHeartbeats 650000 in
/-- On a smooth integral genus-one curve, twisting the conormal by any
degree-zero line gives Euler characteristic minus the anticanonical degree.
The line need not be trivial. -/
theorem conormal_euler [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [Smooth p]
    (dim : topologicalKrullDim X = 3) (i : C ⟶ X) [IsClosedImmersion i]
    [IsIntegral C] [Smooth (i ≫ p)] (d : topologicalKrullDim C = 1) (one : genus (i ≫ p) = 1)
    (T : C.Modules) [Stacks.Ample.IsInvertibleModule C T]
    (zero : invertibleCurveDegree k (i ≫ p) d.le T = 0) :
    let E : C.Modules := Stacks.Conormal.conormalSheaf i
    let A := sheafDual (canonicalBundle p)
    letI := PanelG.threefoldAnticanonicalInvertible p dim
    letI := isInvertible_pullbackObj i A
    ∃ h : (E ⊗ T : C.Modules).IsCoherent,
      @eulerCharacteristic k _ C (i ≫ p) _ (E ⊗ T) h =
        -invertibleCurveDegree k (i ≫ p) d.le ((Scheme.Modules.pullback i).obj A) := by
  letI : MMP.Mori.IsVariety k p := vx.toIsVariety
  letI : IsVariety k (i ≫ p) := {}
  letI : MMP.Mori.IsVariety k (i ≫ p) := inferInstanceAs (IsVariety k (i ≫ p))
  letI : IsCurve k (i ≫ p) := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  letI : SmoothOfRelativeDimension 3 p := MMP.Intersection.smoothOfRelativeDimension_of_isVariety p 3 dim
  letI : SmoothOfRelativeDimension 1 (i ≫ p) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety (i ≫ p) 1 d
  let K := canonicalBundle p
  let A := sheafDual K
  let L := (Scheme.Modules.pullback i).obj A
  let W := Scheme.Hom.relativeDifferentialForms (i ≫ p) 1
  let E : C.Modules := Stacks.Conormal.conormalSheaf i
  let D := Scheme.Modules.exteriorPower E 2
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible p dim
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj i A
  letI : Stacks.Ample.IsInvertibleModule C W :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms (i ≫ p) 1
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2 :=
    Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension i p 3 1
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} D 1 :=
    Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self E 2
  letI : Stacks.Ample.IsInvertibleModule C D :=
    (Stacks.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one C.toRingedSpace D).toAlgebraicGeometry
  letI : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property K :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ K).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms p 3)
  let adj : (Scheme.Modules.pullback i).obj K ≅ D ⊗ W :=
    (PanelG.RegularCut.conormalAdjunction_proved (Spec (.of k)) X C i p 2 1).some
  let ev : A ⊗ K ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.sheaf.obj X.ringCatSheaf.property K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.sheaf.obj X.ringCatSheaf.property K)
  let prod : L ⊗ (D ⊗ W) ≅ 𝟙_ C.Modules :=
    whiskerLeftIso L adj.symm ≪≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i A K).symm ≪≫
      (Scheme.Modules.pullback i).mapIso ev ≪≫ Scheme.Modules.pullbackUnitIso i
  have sum := degree_sum (i ≫ p) d.le L D W prod
  have kw : invertibleCurveDegree k (i ≫ p) d.le W = 0 := by
    simpa only [one,Nat.cast_one,mul_one,sub_self] using canonical_degree (i ≫ p) d.le
  have deg : invertibleCurveDegree k (i ≫ p) d.le D =
      -invertibleCurveDegree k (i ≫ p) d.le L := by rw [kw,add_zero] at sum; omega
  letI : T.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) T
  have coh : (E ⊗ T : C.Modules).IsCoherent := isCoherent_tensorSheaf_of_isCurve k (i ≫ p) E 2 T
  exact ⟨coh, (rank_two_euler (i ≫ p) d.le one E T zero coh).trans
    ((curveDegree_eq_curveDegree_exteriorPower_of_isProper k (i ≫ p) d.le 2 E).trans
      ((invertibleCurveDegree_eq_curveDegree k (i ≫ p) d.le D).symm.trans deg))⟩

end FanoThreefolds.PanelE.GenusBound.Movable
