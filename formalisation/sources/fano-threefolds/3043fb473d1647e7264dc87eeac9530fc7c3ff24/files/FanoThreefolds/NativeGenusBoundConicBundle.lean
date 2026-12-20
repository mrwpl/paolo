import FanoThreefolds.NativeGenusBoundConicScheme
import FanoThreefolds.NativeGenusBoundNormalFrame
import FanoThreefolds.NativeGenusBoundConormalEuler
import FanoThreefolds.PanelGRegularCutNumerics
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch
import StacksFrontier.AlgebraicGeometry.EulerCharTruncation.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch

/-! The fixed plane conic and the rank-two conormal frame criterion.
The numerical input is deduced from its single quadratic equation. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology
open FanoThreefolds.PanelB.DegreeBound.HighDegree
  (markingConic markingConic_integral markingConic_nonzero markingConic_smooth)
open FanoThreefolds.PanelB.LinearSection (One embedding)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic

open GenericNormal
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {C X : Scheme.{u}}

private theorem regular_at_zero {R : Type u} [CommRing R] [IsDomain R]
    (F : R) (nz : F ≠ 0) (p : R →+* k) (van : p F = 0) :
    RingTheory.Sequence.IsRegular R [F] := by
  refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff R F).mpr
    (fun x y h => mul_left_cancel₀ nz h),?_⟩
  rw [Ideal.smul_eq_mul,Ideal.mul_top,Ideal.ofList_singleton]
  apply Ne.symm
  apply ne_top_of_le_ne_top (RingHom.ker_ne_top p)
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr van))

private theorem standard_reg (k : Type u) [Field k] :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) k) [(markingConic k).val] := by
  refine regular_at_zero (markingConic k).val (markingConic_nonzero k)
    (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) k →+* k) ?_
  change (markingConic k).val.coeff 0 = 0
  exact (markingConic k).property.coeff_eq_zero (by simp)

theorem standard_dim (k : Type u) [Field k] [CharZero k] :
    topologicalKrullDim (standard k).subscheme = 1 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let p := projToSpecCoeff k 2
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 2
  letI : IsIntegral (standard k).subscheme := markingConic_integral k
  have cart : Stacks.Divisors.IsEffectiveCartierDivisor (standard k) :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := P)
      (twistingSheaf (polyGrading k 2) (2 : ℤ)) (degreeSection (polyGrading k 2) 2 (markingConic k))
      (degreeSection_ne_zero k 2 2 (markingConic k) (markingConic_nonzero k))
  exact topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k p (standard k)
    cart (d := 1) (PanelG.RegularCut.polynomialProj_dimension k 2)

theorem standard_genus (k : Type u) [Field k] :
    genus ((standard k).subschemeι ≫ projToSpecCoeff k 2) = 0 := by
  have key := finrank_structureSheafCohomology_eq_finrank_twistCohomology_neg k 2 1 2
    (standard k).subschemeι (markingConic k) (markingConic_nonzero k)
    (standard k).ker_subschemeι (isZero_twistCohomology_plane_one k 0)
    (isZero_twistCohomology k 2 0 2 (by norm_num))
  rw [genus_eq_finrank_structureSheafCohomology,key,finrank_twistCohomology_plane_top]

theorem standard_degree (k : Type u) [Field k] [CharZero k] :
    invertibleCurveDegree k ((standard k).subschemeι ≫ projToSpecCoeff k 2)
      (standard_dim k).le (PanelG.RegularCut.cutTwist (standard k).subschemeι 1) = 2 := by
  let d : Fin 1 → ℕ := fun _ => 2
  let F : ∀ i, polyGrading k 2 (d i) := fun _ => markingConic k
  let j := (standard k).subschemeι
  have reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) k)
      (List.ofFn fun i => (F i).val) := by
    change RingTheory.Sequence.IsRegular _ [(markingConic k).val]
    exact standard_reg k
  have eq : j.ker = ⨆ i, PanelG.RegularCut.equationIdeal (F i) := by
    rw [show j.ker = standard k from (standard k).ker_subschemeι]
    change standard k = ⨆ _ : Fin 1, standard k
    simp
  obtain ⟨h,e⟩ := (PanelG.RegularCut.projectiveCutTower d F j reg eq).hyperplaneDegree 1
    (by simp [PanelG.RegularCut.formList])
  have deg := intersectionNumber_one_eq_invertibleCurveDegree k (projToSpecCoeff k 2) j h
    (twistingSheaf (polyGrading k 2) 1)
  exact deg.symm.trans (e.trans (by norm_num [PanelG.RegularCut.formList,List.map_ofFn,List.prod_ofFn,d,F]))

@[instance_reducible] noncomputable local instance frameTensor (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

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

private theorem bundle_from_degree [IsAlgClosed k] [IsIntegral C]
    (q : C ⟶ Spec (.of k)) [IsProper q] [IsCurve k q] (d : topologicalKrullDim C ≤ 1)
    (g : genus q = 0)
    (E : C.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]
    (degree : curveDegree k q d E 2 = 0)
    (a b : E ⟶ functions C) (ind : IndependentPair E a b) :
    Nonempty (E ≅ functions C ⊞ functions C) := by
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k q
  letI coh : E.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k q E 2
  letI : E.IsQuasicoherent := isQuasicoherent_of_isCoherent E
  letI : E.IsFiniteType := coh.isFiniteType
  have rr := eulerCharacteristic_eq_curveDegree_add_genus k q d E 2
  have euler : eulerCharacteristic k q E = 2 := by
    rw [genus_eq_finrank_structureSheafCohomology] at g
    simpa [degree,g] using rr
  have bound := eulerCharacteristic_le_finrank_cohomologyOverField_zero k q E
    (isZero_cohomologyOverField_two_le k q d E)
  rw [euler] at bound
  refine trivial_of_sections E q ?_ ?_ a b ind
  · rw [finrank_globalSectionsOverField]
    exact_mod_cast bound
  · exact (finrank_globalSectionsOverField k q (functions C)).trans
      (finrank_cohomologyOverField_unit_zero_eq_one q)

set_option maxHeartbeats 550000 in
theorem conormal_from_pair [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [Smooth p]
    (dim : topologicalKrullDim X = 3) (i : C ⟶ X) [IsClosedImmersion i]
    [IsIntegral C] [Smooth (i ≫ p)] (d : topologicalKrullDim C = 1) (zero : genus (i ≫ p) = 0)
    (deg : let A := sheafDual (canonicalBundle p)
           letI := PanelG.threefoldAnticanonicalInvertible p dim
           letI := isInvertible_pullbackObj i A
           invertibleCurveDegree k (i ≫ p) d.le ((Scheme.Modules.pullback i).obj A) = 2)
    (a b : bundle i ⟶ functions C) (ind : IndependentPair (bundle i) a b) :
    Nonempty (bundle i ≅ functions C ⊞ functions C) := by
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
  have kw : invertibleCurveDegree k (i ≫ p) d.le W = -2 := by
    simpa only [zero,Nat.cast_zero,mul_zero,zero_sub] using canonical_degree (i ≫ p) d.le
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
  have degree : invertibleCurveDegree k (i ≫ p) d.le D = 0 := by
    have dl : invertibleCurveDegree k (i ≫ p) d.le L = 2 := deg
    rw [kw,dl] at sum
    omega
  exact bundle_from_degree (i ≫ p) d.le zero E
    ((curveDegree_eq_curveDegree_exteriorPower_of_isProper k (i ≫ p) d.le 2 E).trans
      ((invertibleCurveDegree_eq_curveDegree k (i ≫ p) d.le D).symm.trans degree)) a b ind

private theorem rebase_degree (p q : C ⟶ Spec (.of k)) [IsProper p] [IsProper q]
    (d : topologicalKrullDim C ≤ 1) (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (eq : p = q) : invertibleCurveDegree k p d L = invertibleCurveDegree k q d L := by
  cases eq
  rfl

set_option maxHeartbeats 500000 in
/-- For the actual conic in the anticanonical embedding, two independent
motions at the generic point suffice for a globally trivial conormal bundle. -/
theorem trivial_conormal [IsAlgClosed k] [CharZero k] {n : ℕ}
    (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [Smooth p]
    (dim : topologicalKrullDim X = 3)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (comp : LowGenus.CompletePolarization p j)
    (b : Fin (n+1) → One k 2) (span : Submodule.span k (Set.range b) = ⊤)
    (f : (standard k).subscheme ⟶ X) [IsClosedImmersion f]
    (fac : f ≫ j = (standard k).subschemeι ≫ embedding b span) :
    letI : IsIntegral (standard k).subscheme := markingConic_integral k
    ∀ a₀ a₁ : bundle f ⟶ functions (standard k).subscheme,
      IndependentPair (bundle f) a₀ a₁ →
      Nonempty (bundle f ≅ functions (standard k).subscheme ⊞ functions (standard k).subscheme) := by
  letI : IsIntegral (standard k).subscheme := markingConic_integral k
  letI : IsProper p := isProper_of_isProjectiveMorphism p vx.isProjective
  letI : IsProper f := inferInstance
  letI : IsProper (f ≫ p) := inferInstance
  obtain ⟨overk,⟨pol⟩⟩ := plane_polarization j p comp.1 b span f fac
  letI : Smooth (f ≫ p) := by rw [overk]; exact markingConic_smooth k
  have g : genus (f ≫ p) = 0 := by rw [overk]; exact standard_genus k
  let T := PanelG.RegularCut.cutTwist (standard k).subschemeι 1
  let A := sheafDual (canonicalBundle p)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible p dim
  letI := isInvertible_pullbackObj f A
  have iso : (Scheme.Modules.pullback f).obj A ≅ T :=
    (Scheme.Modules.pullback f).mapIso comp.2.1.some.symm ≪≫ pol
  have deg := (invertibleCurveDegree_eq_of_iso k (f ≫ p) (standard_dim k).le iso).trans
    ((rebase_degree (f ≫ p) _ (standard_dim k).le T overk).trans (standard_degree k))
  exact conormal_from_pair p dim f (standard_dim k) g deg

end FanoThreefolds.PanelE.GenusBound.Conic
