import FanoThreefolds.DoubleSolidConstructionBranch
import StacksFrontier.AlgebraicGeometry.Divisors.EtaDerivedBerthelotOgus
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.RegularDivisor
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.SemistableReduction.CyclicCover.ChartRingRegular
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import FanoThreefolds.CubicGeometry
import FanoThreefolds.DoubleCoverAlgebraCore
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpRationalSingularity
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.CoefficientScalars
import FanoThreefolds.DoubleSolidCoverInvariants
import FanoThreefolds.RecognitionSectionsCohomology
import FanoThreefolds.QuadricsSuppliedNumerics
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.CanonicalTwist
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TopDegreeVanishing
import FanoThreefolds.IntrinsicFixedDivisors
import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularityGlobalGeneration
import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidCyclicLineInvertible

namespace FanoThreefolds

theorem doubleSolid_quartic_cartier {k : Type u} [Field k] (F : polyGrading k 3 4)
    (hF : F.val ≠ 0) : Stacks.Divisors.IsEffectiveCartierDivisor (doubleSolidQuarticIdeal F) := by
  let P := DoubleSolidBase k
  let L := doubleSolidTwist k 4
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k 4)
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero L (degreeSection (polyGrading k 3) 4 F)
    (degreeSection_ne_zero k 3 4 F hF)

set_option maxRecDepth 6000 in
/-- On the affine chart with equation (t^2=a), smoothness of the branch
makes the quotient by (a) regular, and the Cartier property makes (a) a
nonzerodivisor. The quadratic root ring is therefore regular. -/
theorem doubleSolid_smooth_of_branch {k : Type u} [Field k] [CharZero k]
    (F : polyGrading k 3 4) (hF : F.val ≠ 0) (hs : IsSmoothQuarticBranch F) :
    Smooth (quarticDoubleProjection F ≫ projToSpecCoeff k 3) := by
  let P := DoubleSolidBase k
  let D := doubleSolidQuarticIdeal F
  let π := quarticDoubleProjection F
  let p := projToSpecCoeff k 3
  let N := doubleSolidTwist k (-2)
  let σ := doubleSolidQuarticPairing F
  letI : SmoothOfRelativeDimension 3 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : Smooth p := SmoothOfRelativeDimension.smooth (n := 3) (f := p)
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : Smooth (D.subschemeι ≫ p) := hs
  letI : IsFinite π := MMP.Mori.isFinite_cyclicCoverToBase N 2 σ (by decide)
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ
  have regP := isRegular_of_smooth_over_field p
  have regD := isRegular_of_smooth_over_field (D.subschemeι ≫ p)
  have hD := doubleSolid_quartic_cartier F hF
  have eqD : MMP.Mori.zeroSchemeIdeal N 2 σ = D := doubleSolid_quartic_branch_agreement F hF
  apply smooth_of_isRegular_over_perfectField
  intro z
  obtain ⟨U, hz, a, φ, hφ, _, hker, hbranch⟩ := MMP.Mori.exists_cyclicCover_chart N 2 σ (π z)
  refine ⟨⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩, hz, ?_⟩
  have ideal : D.ideal U = Ideal.span {a} :=
    (doubleSolid_affineIdealEq (P := P) eqD.symm U).trans hbranch
  letI : IsRegularRing Γ(P, U.1) := ((isRegular_tfae_cover P).out 1 2 rfl rfl).mp regP U
  have nonzero := Stacks.Divisors.Eta.mem_nonZeroDivisors_of_ideal_eq_span D hD U ideal
  have regular : IsRegularRing (Γ(P, U.1) ⧸ Ideal.span {a}) := by
    rw [← ideal]
    exact Abhyankar.isRegularRing_quotient_ideal D
      (((isRegular_tfae D.subscheme).out 1 2 rfl rfl).mp regD).2 U
  let ρ : k →+* Γ(P, U.1) := (P.presheaf.map (homOfLE le_top).op).hom.comp
    ((p.app ⊤).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have unit : IsUnit (2 : Γ(P, U.1)) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : k) ≠ 0)).map ρ
  letI : IsRegularRing (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a)) :=
    Stacks.CyclicCover.isRegularRing_adjoinRoot a (by decide : (2 : ℕ) ≠ 0) unit nonzero regular
  exact IsRegularRing.of_ringEquiv (R := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a))
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ) :
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a) ≃+* Γ(QuarticDoubleCover F, π ⁻¹ᵁ U.1))

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidCyclicLineInvertible
attribute [local instance] FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

theorem doubleSolidBase_negative_sections (k : Type u) [Field k] (n : ℤ) (hn : n < 0) :
    Subsingleton (Γ(doubleSolidTwist k n, ⊤)) := by
  let p := projToSpecCoeff k 3
  let N := doubleSolidTwist k n
  let e : globalSectionsOverField k p N ≅ twistCohomology k 3 n 0 :=
    (cohomologyOverFieldZeroIso k p N).symm ≪≫ cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3 N 0
  letI := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology k 3 n 0 (by omega))
  exact e.toLinearEquiv.toEquiv.subsingleton_congr.mpr inferInstance

/-- On global functions only the even summand contributes. The comparison uses
the unit of the double-cover algebra, so it identifies the actual structure map. -/
theorem doubleSolid_connected_of_algebra {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (F : polyGrading k 3 4) (alg : HasQuarticPushforwardAlgebra π F) :
    ConnectedSpace X := by
  let N := doubleSolidTwist k (-2)
  letI : Subsingleton Γ(N, ⊤) := doubleSolidBase_negative_sections k (-2) (by decide)
  obtain ⟨i, bij, _⟩ := alg
  have hi : ∀ n : Γ(N, ⊤), oddFunction π i ⊤ n = 0 := by
    intro n
    rw [Subsingleton.elim n 0]
    exact map_zero _
  have hπ : Function.Bijective (π.app (⊤ : (DoubleSolidBase k).Opens)) := by
    constructor
    · intro a b eq
      have same : (a, (0 : Γ(N, ⊤))) = (b, 0) :=
        (bij ⊤).1 (by simpa only [hi, add_zero] using eq)
      exact congrArg Prod.fst same
    · intro y
      obtain ⟨⟨a,n⟩, eql⟩ := (bij ⊤).2 y
      exact ⟨a, by simpa only [hi, add_zero] using eql⟩
  let p := projToSpecCoeff k 3
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_coeffToGlobalSections k 3)
  letI : IsIso π.appTop := (ConcreteCategory.isIso_iff_bijective _).2 hπ
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (π ≫ p).appTop) := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    infer_instance
  exact connectedSpace_of_isIso_globalSections k (π ≫ p)

/-- Projectivity, integrality, dimension and the polarization of the actual
double cover of a smooth quartic. -/
theorem doubleSolid_cover_geometry {k : Type u} [Field k] [CharZero k]
    (F : polyGrading k 3 4) (hF : F.val ≠ 0) (hs : IsSmoothQuarticBranch F) :
    let π := quarticDoubleProjection F
    let p := projToSpecCoeff k 3
    IsProjectiveVariety k (π ≫ p) ∧ Smooth (π ≫ p) ∧ IsIntegral (QuarticDoubleCover F) ∧
      topologicalKrullDim (QuarticDoubleCover F) = 3 ∧
      Scheme.Modules.IsAmple (QuarticDoubleCover F) ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 1)) := by
  intro π p
  let P := DoubleSolidBase k
  let Z := QuarticDoubleCover F
  let N := doubleSolidTwist k (-2)
  let σ := doubleSolidQuarticPairing F
  letI : Smooth (π ≫ p) := doubleSolid_smooth_of_branch F hF hs
  letI : IsFinite π := MMP.Mori.isFinite_cyclicCoverToBase N 2 σ (by decide)
  letI : Surjective π := MMP.Mori.surjective_cyclicCoverToBase N 2 σ (by decide)
  letI : ConnectedSpace Z := doubleSolid_connected_of_algebra π F (quarticDoubleProjection_hasAlgebra F)
  letI : IsIntegral Z := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (π ≫ p)
  letI : IsVariety k (π ≫ p) := {}
  let e := (polynomialComparison k 3).iso
  have hbase : e.hom ≫ p = (projectiveSpaceOver 3 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 3).toBase
  have hp : IsProjectiveMorphism p := ⟨3, e.inv, inferInstance,
    by rw [← hbase, e.inv_hom_id_assoc]⟩
  have ample := Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 3
  have hπ := isProjectiveMorphism_of_isFinite π (doubleSolidTwist k 1) ample
  have dimP : topologicalKrullDim P = 3 := by
    simpa only [Nat.card_fin, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] using
      Stacks.ProjectiveSpace.topologicalKrullDim_proj k (Fin 4)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 (doubleSolidTwist k 1) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k 1)
  exact ⟨(isProjectiveVariety_iff k _).2 ⟨inferInstance, hπ.comp hp⟩, inferInstance,
    inferInstance, (topologicalKrullDim_eq_of_isFinite_of_isDominant π).trans dimP,
    isAmple_pullback_of_isFinite π _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 ample)⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology
open Stacks.SheafOfModules (pullbackPicardHom)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidCyclicLineInvertible FanoThreefolds.doubleSolidPullTwist_invertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

@[instance_reducible] private noncomputable local instance coverCanonicalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable def doubleSolidPullTwistZero {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ DoubleSolidBase k) :
    doubleSolidPullTwist π 0 ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pullback π).mapIso
    (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 3)) ≪≫ pullbackObjUnitIsoUnit π

/-- Top cohomology of the inverse quadratic twist comes from the canonical twist of P³. -/
theorem doubleSolid_top_negative_two {k : Type u} [Field k] (F : polyGrading k 3 4) :
    Module.finrank k (cohomologyOverField k (quarticDoubleProjection F ≫ projToSpecCoeff k 3)
      (doubleSolidPullTwist (quarticDoubleProjection F) (-2)) 3) = 1 := by
  let p := projToSpecCoeff k 3
  let T := doubleSolidTwist k
  letI (n : ℤ) : (T n).IsCoherent := AlgebraicGeometry.ProjectiveSpectrum.Proj.isCoherent_twistingSheaf_polyGrading k 3 n
  letI (n : ℤ) := finiteDimensional_cohomologyOverField_of_isProper k p (T n) 3
  obtain ⟨e⟩ := doubleSolid_twist_cohomology F (-2) 3
  rw [e.finrank_eq, Module.finrank_prod]
  have comp (n : ℤ) := (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3 (T n) 3).toLinearEquiv.finrank_eq
  rw [comp, comp]
  letI := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology_top_of_lt k 2 (d := -2) (by decide))
  rw [Module.finrank_zero_of_subsingleton (M := twistCohomology k 3 (-2) 3), zero_add]
  exact (twistCohomologyCanonicalIsoCoeff k 3).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

private theorem solidDualInvertible {X : Scheme.{u}} (w : X.Modules)
    [hw : Stacks.Ample.IsInvertibleModule X w] : Stacks.Ample.IsInvertibleModule X (sheafDual w) := by
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 w :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hw
  exact (Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatSheaf.2 w).toAlgebraicGeometry

attribute [local instance] solidDualInvertible

/-- On the original cover, a canonical inverse-square comparison identifies its dual with
the square of the ample pulled-back hyperplane line. -/
theorem doubleSolid_anticanonical_of_canonical {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (w : X.Modules) [hw : Stacks.Ample.IsInvertibleModule X w]
    (can : w ≅ doubleSolidPullTwist π (-2)) (ample : Scheme.Modules.IsAmple X (doubleSolidPullTwist π 1)) :
    Nonempty (sheafDual w ≅ doubleSolidPullTwist π 1 ⊗ doubleSolidPullTwist π 1) ∧
      Scheme.Modules.IsAmple X (sheafDual w) := by
  let H := doubleSolidPullTwist π 1
  let T := doubleSolidPullTwist π
  let A : X.Modules := sheafDual w
  let HH : X.Modules := H ⊗ H
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 w :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hw
  letI : Stacks.Ample.IsInvertibleModule X A :=
    (Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatSheaf.2 w).toAlgebraicGeometry
  let inv : w ⊗ (H ⊗ H) ≅ 𝟙_ X.Modules :=
    whiskerRightIso can (H ⊗ H) ≪≫ whiskerLeftIso (T (-2)) (doubleSolidPullTwistProduct π 1 1 2 (by decide)) ≪≫
      doubleSolidPullTwistProduct π (-2) 2 0 (by decide) ≪≫ doubleSolidPullTwistZero π
  let sq : A ≅ H ⊗ H :=
    (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 w HH inv).symm
  let pow := Stacks.Ample.tensorPowModule X H
  letI : Stacks.Ample.IsInvertibleModule X (pow 2) := Stacks.Ample.isInvertibleModule_tensorPowModule X H 2
  let e : pow 2 ≅ A := (Stacks.Ample.tensorPowModuleAddIso X H 1 1).symm ≪≫
    whiskerRightIso (Stacks.Ample.tensorPowModuleOneIso X H) (pow 1) ≪≫
    whiskerLeftIso H (Stacks.Ample.tensorPowModuleOneIso X H) ≪≫ sq.symm
  exact ⟨⟨sq⟩, Scheme.Modules.isAmple_of_iso e
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X (pow 2)).2
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 2 (by decide)
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample)))⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleZeroIso tensorPowModuleAddIso)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidCyclicLineInvertible FanoThreefolds.doubleSolidPullTwist_invertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] private noncomputable local instance solidNativeCanonicalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem baseTopRank (k : Type u) [Field k] (d : ℤ) :
    Module.finrank k (cohomologyOverField k (projToSpecCoeff k 3) (doubleSolidTwist k d) 3) =
      Module.finrank k (cohomologyOverField k (projToSpecCoeff k 3) (doubleSolidTwist k (-d-4)) 0) := by
  have h (a : ℤ) (q : ℕ) :=
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3 (doubleSolidTwist k a) q).toLinearEquiv.finrank_eq
  rw [h, h]
  have hi := (serreTwistCohomology k 2 d).degreeTop.toLinearEquiv.finrank_eq
  have lo := (serreTwistCohomology k 2 (-d-4)).degreeZero.toLinearEquiv.finrank_eq
  exact hi.trans (Subspace.dual_finrank_eq.trans lo.symm)

/-- The direct-image splitting and the residue pairing on projective space match top
cohomology of the complementary twist with ordinary sections, for all integral twists. -/
theorem doubleSolid_topRank_eq_sectionRank {k : Type u} [Field k] (F : polyGrading k 3 4) (n : ℤ) :
    let π := quarticDoubleProjection F
    let s := π ≫ projToSpecCoeff k 3
    Module.finrank k (cohomologyOverField k s (doubleSolidPullTwist π (-(n+2))) 3) =
      Module.finrank k (cohomologyOverField k s (doubleSolidPullTwist π n) 0) := by
  intro π s
  let p := projToSpecCoeff k 3
  let B := doubleSolidTwist k
  letI (i : ℤ) : (B i).IsCoherent := AlgebraicGeometry.ProjectiveSpectrum.Proj.isCoherent_twistingSheaf_polyGrading k 3 i
  letI (i : ℤ) (q : ℕ) := finiteDimensional_cohomologyOverField_of_isProper k p (B i) q
  obtain ⟨e₃⟩ := doubleSolid_twist_cohomology F (-(n+2)) 3
  obtain ⟨e₀⟩ := doubleSolid_twist_cohomology F n 0
  rw [e₃.finrank_eq, e₀.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    baseTopRank k (-(n+2)), baseTopRank k (-(n+2)-2)]
  rw [show - -(n+2)-4 = n-2 by omega, show - (-(n+2)-2)-4 = n by omega, add_comm]

private noncomputable def solidPositivePower {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (n : ℕ) :
    tensorPowModule X (doubleSolidPullTwist π 1) (n : ℤ) ≅ doubleSolidPullTwist π (n : ℤ) := by
  induction n with
  | zero => exact tensorPowModuleZeroIso X _ ≪≫ (doubleSolidPullTwistZero π).symm
  | succ n ih =>
    exact (tensorPowModuleAddIso X (doubleSolidPullTwist π 1) (n : ℤ) 1).symm ≪≫
      whiskerRightIso ih _ ≪≫ whiskerLeftIso _ (tensorPowModuleOneIso X _) ≪≫
      doubleSolidPullTwistProduct π (n : ℤ) 1 (n+1 : ℕ) (by omega)

/-- A nonzero section of a line on an integral projective scheme trivializes that line
if tensoring by it preserves the number of sections in every positive twist.
Only one sufficiently positive, generated twist is needed to test surjectivity. -/
private theorem solidLineTrivial_of_twistRanks {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X]
    (H Q : X.Modules) [Stacks.Ample.IsInvertibleModule X H] [Stacks.Ample.IsInvertibleModule X Q]
    (ample : Scheme.Modules.IsAmple X H) (v : Γ(Q, ⊤)) (hv : v ≠ 0)
    (equal : ∀ n : ℕ, let E := tensorPowModule X H (n : ℤ)
      Module.finrank k (globalSectionsOverField k s E) =
        Module.finrank k (globalSectionsOverField k s (Q ⊗ E))) : Nonempty (Q ≅ 𝟙_ X.Modules) := by
  classical
  letI : Q.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s Q
  let t := Stacks.SheafOfModules.sectionsOfTop Q v
  let φ : (𝟙_ X.Modules) ⟶ Q := Q.unitHomEquiv.symm t
  letI : Mono φ := isRegularSection_of_eval_top_ne_zero Q t ((Stacks.SheafOfModules.sectionsOfTop_eval_top Q v).trans_ne hv)
  obtain ⟨a, ha⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple H
    (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X H ample) Q (isQuasicoherent_of_isCoherent Q)
    (_root_.SheafOfModules.IsCoherent.isFiniteType (M := Q))
  let n := a.toNat
  let E := tensorPowModule X H (n : ℤ)
  letI : Stacks.Ample.IsInvertibleModule X E := Stacks.Ample.isInvertibleModule_tensorPowModule X H _
  let T : X.Modules ⥤ X.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj E
  letI : T.IsEquivalence := Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X E
  letI : T.ReflectsIsomorphisms := reflectsIsomorphisms_of_full_and_faithful T
  letI : T.PreservesMonomorphisms := by infer_instance
  let A : X.Modules := (𝟙_ X.Modules) ⊗ E
  let B : X.Modules := Q ⊗ E
  let ψ : A ⟶ B := T.map φ
  letI : Mono ψ := Functor.map_mono T φ
  obtain ⟨σ, _⟩ := ha (n : ℤ) (by dsimp [n]; omega)
  let gen : B.GeneratingSections := _root_.SheafOfModules.GeneratingSections.equivOfIso
    (Stacks.AmplePullbackPart1.tensorIsoTensorModules X Q E) σ
  letI : Stacks.Ample.IsInvertibleModule X B :=
    (Stacks.SheafOfModules.isInvertible_schemeTensor X Q E (Stacks.RelativeVeryAmple.stacksIsInvertible X Q)
      (Stacks.RelativeVeryAmple.stacksIsInvertible X E)).toAlgebraicGeometry
  have cohE : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s E
  have cohB : B.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s B
  let unitIso : A ≅ E := λ_ E
  have cohA : A.IsCoherent := Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_of_iso unitIso.symm cohE
  letI : FiniteDimensional k (globalSectionsOverField k s A) := @recognitionSectionsFinite k _ X s _ A cohA
  letI : FiniteDimensional k (globalSectionsOverField k s B) := @recognitionSectionsFinite k _ X s _ B cohB
  let S : X.Modules ⥤ ModuleCat.{u} k := SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)) ⋙
    ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom
  let l : globalSectionsOverField k s A →ₗ[k] globalSectionsOverField k s B := (S.map ψ).hom
  let sectionIso : globalSectionsOverField k s A ≅ globalSectionsOverField k s E := S.mapIso unitIso
  have dims : Module.finrank k (globalSectionsOverField k s A) = Module.finrank k (globalSectionsOverField k s B) :=
    sectionIso.toLinearEquiv.finrank_eq.trans (equal n)
  have inj : Function.Injective l := Stacks.AlgebraicGeometry.Modules.injective_app_of_mono ψ ⊤
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := l) dims).1 inj
  letI : Epi ψ := epi_of_isGeneratedByGlobalSections_of_surjective ψ ⟨gen⟩
    (surjective_sectionsMap_of_surjective_app_top ψ onto)
  letI : IsIso (T.map φ) := isIso_of_mono_of_epi ψ
  letI : IsIso φ := isIso_of_reflects_iso φ T
  exact ⟨(asIso φ).symm⟩

/-- The canonical module on the actual smooth double cover is O(−2). The proof uses
duality, the polarized direct-image calculation and ampleness over the original field. -/
theorem doubleSolid_native_canonical {k : Type u} [Field k] [CharZero k]
    (F : polyGrading k 3 4) (nonzero : F.val ≠ 0) (smooth : IsSmoothQuarticBranch F) :
    let π := quarticDoubleProjection F
    Nonempty (canonicalBundle (π ≫ projToSpecCoeff k 3) ≅ doubleSolidPullTwist π (-2)) := by
  classical
  intro π
  let X := QuarticDoubleCover F
  let s := π ≫ projToSpecCoeff k 3
  let T := doubleSolidPullTwist π
  let H := T 1
  let w := canonicalBundle s
  obtain ⟨projective, hs, integral, dim, ample⟩ := doubleSolid_cover_geometry F nonzero smooth
  letI : IsProjectiveVariety k s := projective
  letI : Smooth s := hs
  letI : IsIntegral X := integral
  letI : MMP.Mori.IsVariety k s := projective.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI hw : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule X (T n) := doubleSolidPullTwist_invertible π n
  let Q := w ⊗ T 2
  let wInv := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ w).2 hw
  let twoInv := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ (T 2)).2
    (inferInstanceAs (Stacks.Ample.IsInvertibleModule X (T 2)))
  letI : Stacks.Ample.IsInvertibleModule X Q := (Stacks.SheafOfModules.isInvertible_schemeTensor X w (T 2) wInv twoInv).toAlgebraicGeometry
  let cancel (b : ℤ) : T b ⊗ T (-b) ≅ 𝟙_ X.Modules :=
    doubleSolidPullTwistProduct π b (-b) 0 (by omega) ≪≫ doubleSolidPullTwistZero π
  let dual (b : ℤ) : T (-b) ≅ sheafDual (T b) :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 (T b) (T (-b)) (cancel b)
  have one : Module.finrank k (globalSectionsOverField k s Q) = 1 := by
    rw [finrank_globalSectionsOverField]
    exact (recognitionSerreTopRank s dim (T 2) (dual 2) (Iso.refl Q)).symm.trans (doubleSolid_top_negative_two F)
  letI : Nontrivial (globalSectionsOverField k s Q) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : globalSectionsOverField k s Q)
  obtain ⟨qIso⟩ := solidLineTrivial_of_twistRanks s H Q ample v hv (by
    intro n E
    let b : ℤ := (n : ℤ) + 2
    let pow : E ≅ T (n : ℤ) := solidPositivePower π n
    let twist : w ⊗ T b ≅ Q ⊗ E := whiskerLeftIso w
      (doubleSolidPullTwistProduct π 2 n b (by dsimp [b]; omega)).symm ≪≫ (α_ w (T 2) (T n)).symm ≪≫
        whiskerLeftIso Q pow.symm
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
    exact (finrank_cohomologyOverField_eq_of_iso k s pow 0).trans
      ((doubleSolid_topRank_eq_sectionRank F (n : ℤ)).symm.trans (recognitionSerreTopRank s dim (T b) (dual b) twist)))
  exact ⟨(ρ_ w).symm ≪≫ whiskerLeftIso w (cancel 2).symm ≪≫ (α_ w (T 2) (T (-2))).symm ≪≫
    whiskerRightIso qIso (T (-2)) ≪≫ λ_ (T (-2))⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] FanoThreefolds.doubleSolidCyclicLineInvertible FanoThreefolds.doubleSolidPullTwist_invertible

namespace FanoThreefolds

@[instance_reducible] private noncomputable local instance solidPolarizationMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The polarization, canonical line, integral volumes and maximal positive tensor root
of a supplied cover. The argument does not require integral Picard generation. -/
theorem doubleSolid_supplied_polarization_index {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (F : polyGrading k 3 4) (hF : F.val ≠ 0) (smooth : IsSmoothQuarticBranch F) :
    let X := QuarticDoubleCover F
    let π := quarticDoubleProjection F
    let s := π ≫ projToSpecCoeff k 3
    let H := doubleSolidPullTwist π 1
    let w := canonicalBundle s
    let A := sheafDual w
    IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
      ∃ (d : topologicalKrullDim X = 3) (_hp : IsProper s)
        (_hH : Stacks.Ample.IsInvertibleModule X H) (_hw : Stacks.Ample.IsInvertibleModule X w)
        (_hA : Stacks.Ample.IsInvertibleModule X A),
        Nonempty (w ≅ doubleSolidPullTwist π (-2)) ∧ Nonempty (A ≅ H ⊗ H) ∧
        Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
        selfIntersectionNumber k s (𝟙 X) 3 d.le H = 2 ∧ selfIntersectionNumber k s (𝟙 X) 3 d.le A = 16 ∧
        ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
          Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X H h 2) ∧
          ∀ r : ℤ, 0 < r → ∀ (L : X.Modules) (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
            Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X L i r) → r ≤ 2 := by
  intro X π s H w A
  obtain ⟨projective, smoothX, integral, dim, ample⟩ := doubleSolid_cover_geometry F hF smooth
  letI : IsProjectiveVariety k s := projective
  letI : Smooth s := smoothX
  letI : IsIntegral X := integral
  letI : IsProper s := isProper_of_isProjectiveMorphism s projective.isProjective
  letI : MMP.Mori.IsVariety k s := projective.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI hH : Stacks.Ample.IsInvertibleModule X H := doubleSolidPullTwist_invertible π 1
  letI hw : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 w :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hw
  letI hA : Stacks.Ample.IsInvertibleModule X A :=
    (Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatSheaf.2 w).toAlgebraicGeometry
  obtain ⟨can⟩ := doubleSolid_native_canonical F hF smooth
  obtain ⟨⟨square⟩, anticanAmple⟩ := doubleSolid_anticanonical_of_canonical π w can ample
  have degree := doubleSolid_cover_cube F dim
  obtain ⟨vol, iH, root, maximal⟩ := doubleSolid_volume_and_index s dim.le H A square degree
  exact ⟨projective, smoothX, integral, dim, inferInstanceAs (IsProper s), hH, hw, hA,
    ⟨can⟩, ⟨square⟩, ample, anticanAmple, degree, vol, iH, root, maximal⟩

end FanoThreefolds

end

