import FanoThreefolds.NativeGenusBoundConormalEuler
import FanoThreefolds.NativeGenusBoundPencilPoint
import MMP.AlgebraicGeometry.Intersection.InvertibleSheafCurveDegree
import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClassTensor
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.Basic
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Picard.ClosedPointDegreeOne

/-! Riemann–Roch and adjunction along a smooth rational curve.
These calculations do not require a splitting of its normal bundle. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open MMP.Mori (degreeOn)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance rationalNormalTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {X C : Scheme.{u}} [IsIntegral C]

theorem rational_sections (s : C ⟶ Spec (.of k)) [IsProper s] (d : topologicalKrullDim C ≤ 1)
    (zero : genus s = 0) (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (e : ℕ) (pos : 1 ≤ e) (deg : invertibleCurveDegree k s d L = (e : ℤ)) :
    finrank k (globalSectionsOverField k s L) = e + 1 := by
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k s
  have count := finrank_cohomologyOverField_zero_eq_degree_add_one_of_genus_zero k s d L zero
    (by rw [deg]; omega)
  rw [deg] at count
  rw [finrank_globalSectionsOverField]
  omega

theorem rational_pencil (s : C ⟶ Spec (.of k)) [IsProper s] [IsCurve k s] [Smooth s]
    (d : topologicalKrullDim C ≤ 1) (zero : genus s = 0) :
    ∃ Q : C.Modules, ∃ hQ : Stacks.Ample.IsInvertibleModule C Q,
      letI := hQ
      invertibleCurveDegree k s d Q = 1 ∧ ∃ x y : globalSectionsOverField k s Q,
        x ≠ 0 ∧ y ∉ Submodule.span k {x} := by
  obtain ⟨p,_,_,closed⟩ := exists_closedPoint_smoothAt_mem k s isOpen_univ Set.univ_nonempty
  let D := (pointOfClosedPoint s p closed).ker
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    isEffectiveCartierDivisor_ker_pointOfClosedPoint k s closed
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ s).appTop) :=
    isIso_ΓSpecIso_inv_comp_appTop_subschemeι_ker_pointOfClosedPoint k s closed
  let Q := Stacks.Divisors.divisorSheaf D
  letI invQ : Stacks.Ample.IsInvertibleModule C Q := Stacks.Divisors.isInvertible_divisorSheaf D
  have degree : invertibleCurveDegree k s d Q = 1 :=
    invertibleCurveDegree_divisorSheaf_eq_one k s d D
  have dim : 2 ≤ finrank k (globalSectionsOverField k s Q) :=
    (rational_sections s d zero Q 1 le_rfl degree).ge
  obtain ⟨v,ind⟩ := exists_linearIndependent_of_le_finrank dim
  refine ⟨Q,invQ,degree,v 0,v 1,ind.ne_zero 0,?_⟩
  intro mem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  apply ind.notMem_span 1
  rw [← hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0,by simp,rfl⟩)

theorem square_degree (s : X ⟶ Spec (.of k)) (i : C ⟶ X) [IsProper (i ≫ s)]
    (d : topologicalKrullDim C ≤ 1) (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] :
    letI : Stacks.Ample.IsInvertibleModule X (M ⊗ M) :=
      inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
    invertibleCurveDegree k (i ≫ s) d ((Scheme.Modules.pullback i).obj (M ⊗ M)) =
      2 * degreeOn k s i d M := by
  let L := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj i M
  letI : Stacks.Ample.IsInvertibleModule C (L ⊗ L) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule C (Scheme.Modules.tensorObj L L))
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ M) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  have eq : invertibleCurveDegree k (i ≫ s) d (L ⊗ L) =
      invertibleCurveDegree k (i ≫ s) d L + invertibleCurveDegree k (i ≫ s) d L :=
    invertibleCurveDegree_tensorSheaf_eq_add k (i ≫ s) d L L
  rw [two_mul]
  exact (invertibleCurveDegree_eq_of_iso k (i ≫ s) d
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i M M)).trans eq

private theorem canonical_zero (s : C ⟶ Spec (.of k)) [IsProper s]
    [SmoothOfRelativeDimension 1 s] (d : topologicalKrullDim C ≤ 1) (zero : genus s = 0) :
    let W := Scheme.Hom.relativeDifferentialForms s 1
    letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 1
    invertibleCurveDegree k s d W = -2 := by
  let W := Scheme.Hom.relativeDifferentialForms s 1
  letI : Stacks.Ample.IsInvertibleModule C W :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms s 1
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k s
  obtain ⟨dual⟩ := Stacks.Duality.nonempty_dualizingSheafOverField_iso_relativeDifferentials s
  let e : W ≅ Stacks.Duality.dualizingSheafOverField s :=
    Scheme.Modules.exteriorPowerOneIsoSelf s.relativeDifferentials ≪≫ dual.symm
  letI : Stacks.Ample.IsInvertibleModule C (Stacks.Duality.dualizingSheafOverField s) :=
    Stacks.UFDExtensionGlobal.isInvertible_of_iso e inferInstance
  have deg : invertibleCurveDegree k s d W = 2 * (genus s : ℤ) - 2 :=
    (invertibleCurveDegree_eq_of_iso k s d e).trans
      (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k s d)
  rw [zero] at deg
  exact deg.trans (by norm_num)

private theorem opposite_degrees (s : C ⟶ Spec (.of k)) [IsProper s] (d : topologicalKrullDim C ≤ 1)
    (A D W : C.Modules) [Stacks.Ample.IsInvertibleModule C A]
    [Stacks.Ample.IsInvertibleModule C D] [Stacks.Ample.IsInvertibleModule C W]
    (prod : A ⊗ (D ⊗ W) ≅ 𝟙_ C.Modules) (deg : invertibleCurveDegree k s d W = -2) :
    invertibleCurveDegree k s d D = 2 - invertibleCurveDegree k s d A := by
  letI : Stacks.Ample.IsInvertibleModule C (D ⊗ W) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule C (Scheme.Modules.tensorObj D W))
  letI : Stacks.Ample.IsInvertibleModule C (A ⊗ (D ⊗ W)) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule C (Scheme.Modules.tensorObj A (D ⊗ W)))
  have f : invertibleCurveDegree k s d (D ⊗ W) =
      invertibleCurveDegree k s d D + invertibleCurveDegree k s d W :=
    invertibleCurveDegree_tensorSheaf_eq_add k s d D W
  have g : invertibleCurveDegree k s d (A ⊗ (D ⊗ W)) =
      invertibleCurveDegree k s d A + invertibleCurveDegree k s d (D ⊗ W) :=
    invertibleCurveDegree_tensorSheaf_eq_add k s d A (D ⊗ W)
  have h := invertibleCurveDegree_eq_zero_of_iso_unit k s d _ prod
  have hz := g.symm.trans h
  rw [f,deg] at hz
  omega

private theorem normal_sections (s : C ⟶ Spec (.of k)) [IsCurve k s] [IsProper s]
    (d : topologicalKrullDim C ≤ 1) (zero : genus s = 0)
    (E T : C.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]
    [Stacks.Ample.IsInvertibleModule C T] :
    curveDegree k s d E 2 + 2 * (invertibleCurveDegree k s d T + 1) ≤
      (finrank k (globalSectionsOverField k s (E ⊗ T)) : ℤ) := by
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k s
  letI : T.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s T
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} T 1 :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible C T
  let N : C.Modules := E ⊗ T
  letI coh : N.IsCoherent := isCoherent_tensorSheaf_of_isCurve k s E 2 T
  have rank := Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank T 1 (genericPoint C)
  have chiT := eulerCharacteristic_eq_invertibleCurveDegree_add_one_sub_genus k s d T
  have eq := eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add k s E 2 T coh
  rw [rank,chiT,zero] at eq
  have chi : eulerCharacteristic k s N = curveDegree k s d E 2 +
      2 * (invertibleCurveDegree k s d T + 1) := by
    simp only [Nat.cast_one,one_mul,Nat.cast_ofNat,Nat.cast_zero,sub_zero] at eq
    exact eq
  rw [← chi,finrank_globalSectionsOverField]
  exact eulerCharacteristic_le_finrank_cohomologyOverField_zero k s N
    (isZero_cohomologyOverField_two_le k s d N)

set_option maxHeartbeats 650000 in
/-- On the rational curve the conormal has degree 2 minus the
anticanonical degree. After the double twist we therefore have
at least 4e + 4 minus that degree in normal derivatives. -/
theorem rational_normal_bound (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3)
    (i : C ⟶ X) [IsClosedImmersion i] [Smooth (i ≫ s)] [IsProper (i ≫ s)]
    (d : topologicalKrullDim C = 1) (zero : genus (i ≫ s) = 0)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let E := twistedConormal i (M ⊗ M)
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2 ∧
      FiniteDimensional k (globalSectionsOverField k (i ≫ s) E) ∧
      4 * degreeOn k s i d.le M + 4 - degreeOn k s i d.le A ≤
        (finrank k (globalSectionsOverField k (i ≫ s) E) : ℤ) := by
  letI : MMP.Mori.IsVariety k s := vx.toIsVariety
  letI : IsVariety k (i ≫ s) := { toIsIntegral := inferInstance }
  letI : MMP.Mori.IsVariety k (i ≫ s) := inferInstanceAs (IsVariety k (i ≫ s))
  letI : IsCurve k (i ≫ s) := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : SmoothOfRelativeDimension 1 (i ≫ s) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety (i ≫ s) 1 d
  let K := canonicalBundle s
  let A := sheafDual K
  let B := (Scheme.Modules.pullback i).obj A
  let W := Scheme.Hom.relativeDifferentialForms (i ≫ s) 1
  let E : C.Modules := Stacks.Conormal.conormalSheaf i
  let D := Scheme.Modules.exteriorPower E 2
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : Stacks.Ample.IsInvertibleModule C B := isInvertible_pullbackObj i A
  letI : Stacks.Ample.IsInvertibleModule C W :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms (i ≫ s) 1
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2 :=
    Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension i s 3 1
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} D 1 :=
    Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self E 2
  letI : Stacks.Ample.IsInvertibleModule C D :=
    (Stacks.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one C.toRingedSpace D).toAlgebraicGeometry
  letI : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property K :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ K).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  let adj : (Scheme.Modules.pullback i).obj K ≅ D ⊗ W :=
    (PanelG.RegularCut.conormalAdjunction_proved (Spec (.of k)) X C i s 2 1).some
  let ev : A ⊗ K ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.sheaf.obj X.ringCatSheaf.property K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.sheaf.obj X.ringCatSheaf.property K)
  let prod : B ⊗ (D ⊗ W) ≅ 𝟙_ C.Modules :=
    whiskerLeftIso B adj.symm ≪≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i A K).symm ≪≫
      (Scheme.Modules.pullback i).mapIso ev ≪≫ Scheme.Modules.pullbackUnitIso i
  have degree : curveDegree k (i ≫ s) d.le E 2 = 2 - degreeOn k s i d.le A :=
    (curveDegree_eq_curveDegree_exteriorPower_of_isProper k (i ≫ s) d.le 2 E).trans
      ((invertibleCurveDegree_eq_curveDegree k (i ≫ s) d.le D).symm.trans
        (opposite_degrees (i ≫ s) d.le B D W prod (canonical_zero (i ≫ s) d.le zero)))
  let T := (Scheme.Modules.pullback i).obj (M ⊗ M)
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ M) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  letI : Stacks.Ample.IsInvertibleModule C T := isInvertible_pullbackObj i (M ⊗ M)
  letI : T.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (i ≫ s) T
  letI : (E ⊗ T : C.Modules).IsCoherent := isCoherent_tensorSheaf_of_isCurve k (i ≫ s) E 2 T
  refine ⟨rank_twist E T 2,
    inferInstanceAs (FiniteDimensional k (globalSectionsOverField k (i ≫ s) (E ⊗ T))),?_⟩
  have lower := normal_sections (i ≫ s) d.le zero E T
  have dt : invertibleCurveDegree k (i ≫ s) d.le T = 2 * degreeOn k s i d.le M :=
    square_degree s i d.le M
  rw [degree,dt] at lower
  refine le_trans ?_ lower
  exact le_of_eq (by ring)

end
end FanoThreefolds.PanelE.GenusBound.Ratio
