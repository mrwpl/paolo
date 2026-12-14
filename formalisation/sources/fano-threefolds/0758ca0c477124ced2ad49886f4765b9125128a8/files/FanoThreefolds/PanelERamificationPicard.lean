import FanoThreefolds.CubicPicardAmbient
import FanoThreefolds.CubicPicardLefschetz
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.ClosedUnionExactSequence
import FanoThreefolds.PanelBRestartBoundCombined
import FanoThreefolds.PanelBSectionHilbertSeries
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import FanoThreefolds.QuarticAuxiliaryPicard
import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.LongExactSequence
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.Basic
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Cohomology.Generators (unitsSheaf)
open Stacks.Cohomology.LerayLowDegree (abelianCohomology abelianEdgeMap)
open Stacks.Cohomology.ModuleComparison
open Stacks.Picard.FirstCohomology (h1UnitsAddEquivPicard h1UnitsAddEquivPicard_naturality)
open Stacks.PuncturedSpectrumPicard (cohomologyRightDerivedExtIso unitsPushforwardMap_eq_unitsRestriction)
open Stacks.Thickenings
open Stacks.SheafOfModules (pullbackPicardHom)

universe u
namespace FanoThreefolds.PanelE.RamificationPicard

attribute [local implicit_reducible] TopCat.Sheaf structureSheafRing SheafOfModules.toSheaf
attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

private theorem injective_conjugate {A B C D : Type*} (f : A → B) (g : C → D)
    (a : A ≃ C) (b : B ≃ D) (w : ∀ x, g (a x) = b (f x)) (inj : Function.Injective f) :
    Function.Injective g := by
  intro x y h
  obtain ⟨x, rfl⟩ := a.surjective x
  obtain ⟨y, rfl⟩ := a.surjective y
  exact congrArg a (inj (b.injective ((w x).symm.trans (h.trans (w y)))))

/-- Vanishing of the first additive cohomology of a square-zero ideal makes
the actual pullback of invertible sheaves injective on their Picard group. -/
theorem injective_pullbackPicard_of_firstOrder_idealH1 {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    (hi : IsFirstOrderThickening i)
    (kernelH1 : IsZero (Hgroup Y.ringCatSheaf ⊤ 1 (idealModuleSheaf i))) :
    Function.Injective (pullbackPicardHom i) := by
  have unitsInj : Function.Injective (unitsToSubCohomology i 1) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_idealToUnitsCohomology i hi 1 x).1 hx
    have hy : y = 0 :=
      eq_zero_sheafH_of_isZero_schemeHgroupTop Y 1 (idealModuleSheaf i) kernelH1 y
    exact (congrArg (idealToUnitsCohomology i hi 1) hy).trans (idealToUnitsCohomology i hi 1).map_zero
  have derivedInj : Function.Injective ((abelianCohomology.{u,u} Y ⊤ 1).map
      (unitsRestrictionSheafHom i)) := by
    refine injective_conjugate (unitsToSubCohomology i 1) _
      ((cohomologyRightDerivedExtIso Y).app
        (unitsSheaf Y.toLocallyRingedSpace.toRingedSpace)).symm.addCommGroupIsoToAddEquiv.toEquiv
      ((cohomologyRightDerivedExtIso Y).app
        (pushforwardUnitsSheaf i)).symm.addCommGroupIsoToAddEquiv.toEquiv ?_ unitsInj
    intro x
    exact (ConcreteCategory.congr_hom
      ((cohomologyRightDerivedExtIso Y).inv.naturality (unitsRestrictionSheafHom i)) x).symm
  have edge := bijective_abelianEdgeMap_of_isClosedEmbedding i.base hi.1.isClosedEmbedding
    (unitsSheaf Z.toLocallyRingedSpace.toRingedSpace)
  let e := AddEquiv.ofBijective ((abelianEdgeMap.{u,u} i.base 1).app
    (unitsSheaf Z.toLocallyRingedSpace.toRingedSpace)).hom edge
  have actual : Function.Injective (Stacks.Picard.schemePullbackClass i) := by
    refine injective_conjugate ((abelianCohomology.{u,u} Y ⊤ 1).map
      (unitsRestrictionSheafHom i)) _ (h1UnitsAddEquivPicard Y).toEquiv
      ((e.trans (h1UnitsAddEquivPicard Z)).toEquiv) ?_ derivedInj
    intro c
    rw [← unitsPushforwardMap_eq_unitsRestriction]
    exact (h1UnitsAddEquivPicard_naturality i c).symm
  intro a b h
  exact actual ((schemePullbackClass_eq_pullbackPicardHom i a).trans
    (h.trans (schemePullbackClass_eq_pullbackPicardHom i b).symm))

/-- Applying one derived cohomology functor to the three kernels of a
composition of quotient maps computes the needed ideal on a nested subscheme. -/
private theorem isZero_kernel_of_two_quotients {X : Scheme.{u}} {A B C : X.Modules}
    (f : A ⟶ B) (g : B ⟶ C) [Epi f]
    (h₁ : IsZero (Hgroup X.ringCatSheaf ⊤ 1 (kernel (f ≫ g))))
    (h₂ : IsZero (Hgroup X.ringCatSheaf ⊤ 2 (kernel f))) :
    IsZero (Hgroup X.ringCatSheaf ⊤ 1 (kernel g)) := by
  let E := kernelCokernelCompSequence_exact f g
  let S : ShortComplex X.Modules := (kernelCokernelCompSequence f g).sc E.toIsComplex 0
  have hSE : S.ShortExact := by
    refine { exact := E.exact 0 (by decide), mono_f := ?_, epi_g := ?_ }
    · change Mono ((kernelCokernelCompSequence f g).map' 0 1)
      infer_instance
    · apply (E.exact 1 (by decide)).epi_f
      exact (isZero_cokernel_of_epi f).eq_of_tgt _ _
  let Q := Stacks.Cohomology.sectionsFunctor X ⊤
  have hz := Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_X₃ hSE Q 1
    ((isZero_rightDerived_evaluation_iff_isZero_hgroup X.ringCatSheaf ⊤ 1 _).mpr h₁)
    ((isZero_rightDerived_evaluation_iff_isZero_hgroup X.ringCatSheaf ⊤ 2 _).mpr h₂)
  exact (isZero_rightDerived_evaluation_iff_isZero_hgroup X.ringCatSheaf ⊤ 1 _).mp hz

private theorem nonempty_iso_kernel_postcomp {C : Type*} [Category C] [Abelian C]
    {A B T P : C} (f : A ⟶ B) (tail : B ⟶ T) (mono : Mono tail)
    (before : Nonempty (P ≅ kernel f)) : Nonempty (P ≅ kernel (f ≫ tail)) := by
  letI : Mono tail := mono
  obtain ⟨e⟩ := before
  exact ⟨e ≪≫ (kernelCompMono f tail).symm⟩

set_option maxHeartbeats 850000 in
private theorem nestedQuotientKernelH1 {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J)
    (oldH1 : IsZero (Hgroup X.ringCatSheaf ⊤ 1 (idealModuleSheaf J.subschemeι)))
    (newH2 : IsZero (Hgroup X.ringCatSheaf ⊤ 2 (idealModuleSheaf I.subschemeι))) :
    IsZero (Hgroup X.ringCatSheaf ⊤ 1
      (kernel (Scheme.IdealSheafData.closedSubschemeRestriction h) : X.Modules)) := by
  let f := Scheme.IdealSheafData.ambientToClosedSubscheme I
  let g := Scheme.IdealSheafData.closedSubschemeRestriction h
  let q := Scheme.IdealSheafData.ambientToClosedSubscheme J
  have hfg : f ≫ g = q := Scheme.IdealSheafData.ambientToClosedSubscheme_comp_closedSubschemeRestriction h
  letI : Epi f := (Stacks.Cohomology.AmpleH1.shortExact_idealSheaf I.subschemeι).epi_g
  have ker1 : IsZero (Hgroup X.ringCatSheaf ⊤ 1 (kernel (f ≫ g))) := by
    let e : (kernel (f ≫ g) : X.Modules) ≅ kernel q :=
      eqToIso (congrArg (fun t : Scheme.IdealSheafData.ambientStructureSheaf X ⟶
        Scheme.IdealSheafData.closedSubschemeStructureSheaf J => (kernel t : X.Modules)) hfg)
    exact oldH1.of_iso ((Hfunctor X.ringCatSheaf ⊤ 1).mapIso e)
  exact isZero_kernel_of_two_quotients f g ker1 newH2

private theorem moduleIdeal_eq_kernel {Y Z : Scheme.{u}} (z : Z ⟶ Y) :
    (idealModuleSheaf z : Y.Modules) = kernel (Scheme.IdealSheafData.ambientToPushforward z) := rfl

private theorem pushforwardIdeal_iso_kernel {X Y Z : Scheme.{u}} (z : Z ⟶ Y) (i : Y ⟶ X) :
    Nonempty ((Scheme.Modules.pushforward i).obj (idealModuleSheaf z) ≅
      (kernel ((Scheme.Modules.pushforward i).map
        (Scheme.IdealSheafData.ambientToPushforward z)) : X.Modules)) := by
  let F := Scheme.Modules.pushforward i
  exact ⟨F.mapIso (eqToIso (moduleIdeal_eq_kernel z)) ≪≫
    PreservesKernel.iso F (Scheme.IdealSheafData.ambientToPushforward z)⟩

set_option maxHeartbeats 850000 in
private theorem nestedIdealPushforwardIsoKernel {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) : Nonempty ((Scheme.Modules.pushforward I.subschemeι).obj
      (idealModuleSheaf (Scheme.IdealSheafData.inclusion h)) ≅
      (kernel (Scheme.IdealSheafData.closedSubschemeRestriction h) : X.Modules)) := by
  unfold Scheme.IdealSheafData.closedSubschemeRestriction
  refine nonempty_iso_kernel_postcomp (C := X.Modules) _ _ ?_ ?_
  · apply CategoryTheory.mono_comp'
    · let e := (Scheme.Modules.pushforwardComp (Scheme.IdealSheafData.inclusion h) I.subschemeι).app
          (_root_.SheafOfModules.unit J.subscheme.ringCatSheaf)
      letI : IsIso e.hom := e.isIso_hom
      exact IsIso.mono_of_iso e.hom
    · exact IsIso.mono_of_iso _
  · exact pushforwardIdeal_iso_kernel (Scheme.IdealSheafData.inclusion h) I.subschemeι

/-- The two ambient ideal sequences imply injectivity for the actual map
between nested closed schemes whenever its defining ideal is square-zero. -/
theorem injective_nested_pullbackPicard {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) (squareZero : IsFirstOrderThickening (Scheme.IdealSheafData.inclusion h))
    (oldH1 : IsZero (Hgroup X.ringCatSheaf ⊤ 1 (idealModuleSheaf J.subschemeι)))
    (newH2 : IsZero (Hgroup X.ringCatSheaf ⊤ 2 (idealModuleSheaf I.subschemeι))) :
    Function.Injective (pullbackPicardHom (Scheme.IdealSheafData.inclusion h)) := by
  let z := Scheme.IdealSheafData.inclusion h
  obtain ⟨e⟩ := nestedIdealPushforwardIsoKernel h
  apply injective_pullbackPicard_of_firstOrder_idealH1 z squareZero
  apply (Stacks.Cohomology.ClosedImmersion.isZero_hgroup_iff_pushforward I.subschemeι _ 1).mpr
  exact (nestedQuotientKernelH1 h oldH1 newH2).of_iso ((Hfunctor X.ringCatSheaf ⊤ 1).mapIso e)

end FanoThreefolds.PanelE.RamificationPicard

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Ample (tensorPowModule)
open Stacks.SheafOfModules (pullbackPicardHom)
open Stacks.Thickenings (idealModuleSheaf)
open Stacks.Cohomology.ModuleComparison
open Stacks.Divisors (invertibleSheaf IsEffectiveCartierDivisor)
universe u

namespace FanoThreefolds.PanelE.RamificationPicard
noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (R : X.IdealSheafData) [IsEffectiveCartierDivisor R]
  (ample : Scheme.Modules.IsAmple X (invertibleSheaf R))

/-- The defining ideal of nR is the genuine negative n-th tensor power of O(R). -/
theorem idealPower_iso_antiTwist {X : Scheme.{u}} (C : X.IdealSheafData)
    [IsEffectiveCartierDivisor C] (n : ℕ) :
    letI : Stacks.Ample.IsInvertibleModule X (invertibleSheaf C) :=
      (Stacks.Divisors.isInvertible_invertibleSheaf_picard C).toAlgebraicGeometry
    Nonempty (idealModuleSheaf (C ^ n).subschemeι ≅
      tensorPowModule X (invertibleSheaf C) (-(n : ℤ))) := by
  let A : X.Modules := invertibleSheaf C
  letI : IsEffectiveCartierDivisor (C ^ n) := Stacks.Divisors.isEffectiveCartierDivisor_pow ‹_› n
  letI : Stacks.Ample.IsInvertibleModule X A :=
    (Stacks.Divisors.isInvertible_invertibleSheaf_picard C).toAlgebraicGeometry
  let P : X.Modules := tensorPowModule X A (-(n : ℤ))
  have pI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
      (Stacks.Ample.isInvertibleModule_tensorPowModule X A (-(n : ℤ)))
  apply (X.picardClass_eq_iff (idealModuleSheaf (C ^ n).subschemeι) P
    (Stacks.Divisors.isInvertible_negativeTwist_picard (C ^ n)) pI).1
  calc
    Stacks.Divisors.negativeTwistPicardClass (C ^ n) = -Stacks.Divisors.picardClass (C ^ n) :=
      Stacks.Divisors.negativeTwistPicardClass_eq_neg _
    _ = -((n : ℤ) • Stacks.Divisors.picardClass C) :=
      congrArg Neg.neg (Stacks.Divisors.picardClass_pow C n)
    _ = (-(n : ℤ)) • Stacks.Divisors.picardClass C := (neg_zsmul _ _).symm
    _ = X.picardClass P pI := (PanelB.DegreeBound.amplePower_picardClass A (-(n : ℤ))).symm

include s hd ample in
/-- Kodaira vanishing on the ambient smooth threefold applies to the actual
ideal sheaf of every positive multiple of its ample divisor. -/
theorem idealPower_lowCohomology (n : ℕ) (pos : 0 < n) (q : ℕ) (hq : q < 3) :
    IsZero (Hgroup X.ringCatSheaf ⊤ q (idealModuleSheaf (R ^ n).subschemeι)) := by
  let A : X.Modules := invertibleSheaf R
  letI : Stacks.Ample.IsInvertibleModule X A :=
    (Stacks.Divisors.isInvertible_invertibleSheaf_picard R).toAlgebraicGeometry
  obtain ⟨e⟩ := idealPower_iso_antiTwist R n
  have vanish := PanelB.negativeTwistCohomology s hd A ample (-(n : ℤ)) (by omega) q hq
  letI := (cohomologyOverFieldIso k s e q).toLinearEquiv.toEquiv.subsingleton_congr.mpr vanish
  exact (isZero_cohomologyOverField_iff_isZero_hgroup k s _ q).1 (ModuleCat.isZero_of_subsingleton _)

include s hd ample in
/-- Actual pullback from the next infinitesimal neighbourhood to the preceding one. -/
theorem injective_powerStep (n : ℕ) :
    Function.Injective (pullbackPicardHom (Scheme.IdealSheafData.inclusion
      (Stacks.Thickenings.idealSheaf_pow_le_pow_right (I := R) (Nat.le_succ (n + 1))))) := by
  let h : R ^ (n + 2) ≤ R ^ (n + 1) :=
    Stacks.Thickenings.idealSheaf_pow_le_pow_right (Nat.le_succ (n + 1))
  apply injective_nested_pullbackPicard h
  · apply Stacks.Thickenings.isFirstOrderThickening_inclusion_of_sq_le
    rw [← pow_mul]
    exact Stacks.Thickenings.idealSheaf_pow_le_pow_right (by omega)
  · exact idealPower_lowCohomology s hd R ample (n+1) (by omega) 1 (by decide)
  · exact idealPower_lowCohomology s hd R ample (n+2) (by omega) 2 (by decide)

include s hd ample in
/-- Pullback from the first thickening 2R to R is injective on integral Picard groups. -/
theorem injective_ramificationFirstThickening (h : R ^ 2 ≤ R) :
    Function.Injective (pullbackPicardHom (Scheme.IdealSheafData.inclusion h)) := by
  apply injective_nested_pullbackPicard h
  · exact Stacks.Thickenings.isFirstOrderThickening_inclusion_of_sq_le h le_rfl
  · exact (congrArg (fun D : X.IdealSheafData =>
      IsZero (Hgroup X.ringCatSheaf ⊤ 1 (idealModuleSheaf D.subschemeι))) (pow_one R)).mp
      (idealPower_lowCohomology s hd R ample 1 (by decide) 1 (by decide))
  · exact idealPower_lowCohomology s hd R ample 2 (by decide) 2 (by decide)

include s hd ample in
theorem powerRestriction_eq_zero (c : X.picardGroup) (h : pullbackPicardHom R.subschemeι c = 0)
    (n : ℕ) : pullbackPicardHom (R ^ (n + 1)).subschemeι c = 0 := by
  induction n with
  | zero =>
    exact (congrArg (fun D : X.IdealSheafData => pullbackPicardHom D.subschemeι c = 0)
      (pow_one R)).mpr h
  | succ n ih =>
    let le := Stacks.Thickenings.idealSheaf_pow_le_pow_right (I := R) (Nat.le_succ (n+1))
    let j := Scheme.IdealSheafData.inclusion le
    let incr := (R^(n+2)).subschemeι
    have triangle : j ≫ incr = (R^(n+1)).subschemeι := Scheme.IdealSheafData.inclusion_subschemeι le
    have step : Function.Injective (pullbackPicardHom j) := injective_powerStep s hd R ample n
    exact step (show pullbackPicardHom j (pullbackPicardHom incr c) = pullbackPicardHom j 0 from calc
      _ = pullbackPicardHom (j ≫ incr) c := (Stacks.SheafOfModules.pullbackPicardHom_comp_apply j incr c).symm
      _ = pullbackPicardHom (R^(n+1)).subschemeι c :=
        congrArg (fun t : (R^(n+1)).subscheme ⟶ X => pullbackPicardHom t c) triangle
      _ = 0 := ih
      _ = pullbackPicardHom j 0 := (pullbackPicardHom j).map_zero.symm)

end
end FanoThreefolds.PanelE.RamificationPicard

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso tensorPowModuleZeroIso)
open Stacks.Divisors (invertibleSheaf IsEffectiveCartierDivisor)
open Stacks.SheafOfModules (pullbackPicardHom schemeTensorPower isInvertible_schemeTensorPower)
open Stacks.Cohomology.ModuleComparison
open Stacks.Thickenings (idealModuleSheaf)

universe u
namespace FanoThreefolds.PanelE.RamificationPicard
noncomputable section

@[instance_reducible]
private noncomputable local instance ramificationRestrictionMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (R : X.IdealSheafData) [IsEffectiveCartierDivisor R]
  (ample : Scheme.Modules.IsAmple X (invertibleSheaf R))

include s hd in
/-- Serre duality on the same smooth threefold turns vanishing of a high positive
twist of the canonical sheaf into the needed low-cohomology statement. -/
private theorem idealTwistH1_of_complementaryH2
    (L S : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (e : S ≅ sheafDual L)
    (vanish : IsZero (Hgroup X.ringCatSheaf ⊤ 2 (canonicalBundle s ⊗ L : X.Modules))) :
    IsZero (Hgroup X.ringCatSheaf ⊤ 1 S) := by
  let G : X.Modules := canonicalBundle s ⊗ L
  have h2 : Subsingleton (cohomologyOverField k s G 2) :=
    ModuleCat.subsingleton_of_isZero ((isZero_cohomologyOverField_iff_isZero_hgroup k s G 2).2 vanish)
  have hd2 := (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s G 2
    ).toEquiv.subsingleton_congr.mp h2
  have h1 := (MMP.Mori.subsingleton_dual_iff_subsingleton_exteriorPower_tensor s
    ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) 3 hd L (1 : ℤ)).mpr hd2
  letI : Subsingleton (cohomologyOverField k s (sheafDual L) 1) :=
    (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s (sheafDual L) 1
      ).toEquiv.subsingleton_congr.mpr h1
  letI := (cohomologyOverFieldIso k s e 1).toLinearEquiv.toEquiv.subsingleton
  exact (isZero_cohomologyOverField_iff_isZero_hgroup k s S 1).1 (ModuleCat.isZero_of_subsingleton _)

/-- The two displayed tensor products are actual inverse sheaves. -/
private def inverseOfProduct {Y : Scheme.{u}} (I H J M : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y (I ⊗ H)]
    (eH : H ⊗ J ≅ 𝟙_ Y.Modules) (eM : I ⊗ M ≅ 𝟙_ Y.Modules) :
    J ⊗ M ≅ sheafDual (I ⊗ H) := by
  let L : Y.Modules := I ⊗ H
  let N : Y.Modules := J ⊗ M
  let evaluation : L ⊗ N ≅ 𝟙_ Y.Modules :=
    (α_ I H N) ≪≫ whiskerLeftIso I ((α_ H J M).symm ≪≫ whiskerRightIso eH M ≪≫ (λ_ M)) ≪≫ eM
  exact Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf Y.presheaf Y.ringCatSheaf.2
    L N evaluation

/-- Invertibility for the fixed sheaf tensor used in the Cartier sequence. -/
private theorem invertible_actualTensor (Y : Scheme.{u}) (S T : Y.Modules)
    [hS : Stacks.Ample.IsInvertibleModule Y S] [hT : Stacks.Ample.IsInvertibleModule Y T] :
    Stacks.Ample.IsInvertibleModule Y (S ⊗ T) :=
  (Stacks.SheafOfModules.isInvertible_schemeTensor Y S T
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ S).2 hS)
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ T).2 hT)).toAlgebraicGeometry

include s hd ample in
/-- Some positive thickening has surjective actual restriction of sections of
any supplied invertible sheaf. The exponent may depend on that sheaf. -/
theorem exists_power_surjective_restriction (M : X.Modules)
    [hM : Stacks.Ample.IsInvertibleModule X M] :
    ∃ n : ℕ, Function.Surjective (pullbackSectionTop (R ^ (n+1)).subschemeι M) := by
  let A : X.Modules := invertibleSheaf R
  letI : Stacks.Ample.IsInvertibleModule X A :=
    (Stacks.Divisors.isInvertible_invertibleSheaf_picard R).toAlgebraicGeometry
  let I := tensorPowModule X M (-1)
  letI : Stacks.Ample.IsInvertibleModule X I := Stacks.Ample.isInvertibleModule_tensorPowModule X M _
  let W : X.Modules := canonicalBundle s
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI : Stacks.Ample.IsInvertibleModule X W := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  let F : X.Modules := W ⊗ I
  letI : Stacks.Ample.IsInvertibleModule X F := invertible_actualTensor X W I
  letI : F.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s F
  obtain ⟨m, hm⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist s F A
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 ample)
  let z : ℤ := ((m+1 : ℕ) : ℤ)
  let P := tensorPowModule X A
  let D := R ^ (m+1)
  obtain ⟨eJ⟩ := idealPower_iso_antiTwist R (m+1)
  let eH : P z ⊗ P (-z) ≅ 𝟙_ X.Modules := tensorPowModuleAddIso X A z (-z) ≪≫
    eqToIso (congrArg P (add_neg_cancel z)) ≪≫ tensorPowModuleZeroIso X A
  let eM : I ⊗ M ≅ 𝟙_ X.Modules := whiskerLeftIso I (tensorPowModuleOneIso X M).symm ≪≫
    tensorPowModuleAddIso X M (-1) 1 ≪≫ tensorPowModuleZeroIso X M
  let L : X.Modules := I ⊗ P z
  letI : Stacks.Ample.IsInvertibleModule X (P z) := Stacks.Ample.isInvertibleModule_tensorPowModule X A z
  letI : Stacks.Ample.IsInvertibleModule X L := invertible_actualTensor X I (P z)
  let J : X.Modules := idealModuleSheaf D.subschemeι
  let eig : J ≅ P (-z) := eJ
  let e : J ⊗ M ≅ sheafDual L :=
    whiskerRightIso eig M ≪≫ inverseOfProduct I (P z) (P (-z)) M eH eM
  have h2 : IsZero (Hgroup X.ringCatSheaf ⊤ 2 (F ⊗ P z : X.Modules)) := hm (m+1) 2 (by omega) (by decide)
  let reassoc : (W ⊗ L : X.Modules) ≅ (F ⊗ P z : X.Modules) := (α_ W I (P z)).symm
  have v2 : IsZero (Hgroup X.ringCatSheaf ⊤ 2 (W ⊗ L : X.Modules)) :=
    h2.of_iso ((Hfunctor X.ringCatSheaf ⊤ 2).mapIso reassoc)
  have v1 := idealTwistH1_of_complementaryH2 s hd L _ e v2
  obtain ⟨zseq, exactSeq⟩ := Stacks.Divisors.exists_shortExact_invertibleTwist D M hM
  exact ⟨m, Stacks.SerreAffinenessCriterion.surjective_app_of_isZero_hgroup_one X ⊤ exactSeq v1⟩

include s hd ample in
/-- Restriction from the smooth projective threefold to its nonempty ample
effective Cartier divisor is injective on the actual integral Picard group. -/
theorem injective_ramificationRestriction (hne : Nonempty R.subscheme) :
    Function.Injective (pullbackPicardHom R.subschemeι) := by
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  change pullbackPicardHom R.subschemeι (X.picardClass (L : X.Modules) hL) = 0 at hc
  have sections (M : X.Modules) (hM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M)
      (hm : pullbackPicardHom R.subschemeι (X.picardClass M hM) = 0) : Nontrivial Γ(M, ⊤) := by
    letI := hM.toAlgebraicGeometry
    obtain ⟨n, sur⟩ := exists_power_surjective_restriction s hd R ample M
    let D := R ^ (n+1)
    let i := D.subschemeι
    have hzero : pullbackPicardHom i (X.picardClass M hM) = 0 := powerRestriction_eq_zero s hd R ample _ hm n
    obtain ⟨e⟩ := (D.subscheme.picardClass_eq_zero_iff _ _).1
      ((Stacks.SheafOfModules.pullbackPicardHom_picardClass i M hM).symm.trans hzero)
    have le : D ≤ R := by
      simpa only [pow_one] using Stacks.Thickenings.idealSheaf_pow_le_pow_right (I := R)
        (Nat.succ_le_succ (Nat.zero_le n))
    let xi : D.subscheme := (Scheme.IdealSheafData.inclusion le) (Classical.choice hne)
    letI : Nonempty (⊤ : D.subscheme.Opens) := ⟨⟨xi, Set.mem_univ xi⟩⟩
    letI : Nontrivial Γ(D.subscheme, ⊤) := Scheme.component_nontrivial D.subscheme ⊤
    let v : Γ((Scheme.Modules.pullback i).obj M, ⊤) ≃ Γ(D.subscheme, ⊤) :=
      (sectionsLinearEquivOfIso e ⊤).toEquiv
    have p : Function.Surjective (pullbackSectionTop i M) := sur
    exact (v.surjective.comp p).nontrivial
  let I := schemeTensorPower X L hL (-1)
  have hI := isInvertible_schemeTensorPower X L hL (-1)
  have hi : pullbackPicardHom R.subschemeι (X.picardClass I hI) = 0 := calc
    _ = pullbackPicardHom R.subschemeι ((-1 : ℤ) • X.picardClass L hL) :=
      congrArg (pullbackPicardHom _) (Stacks.SheafOfModules.picardClass_schemeTensorPower X L hL (-1))
    _ = (-1 : ℤ) • pullbackPicardHom R.subschemeι (X.picardClass L hL) := map_zsmul _ _ _
    _ = 0 := (congrArg ((-1 : ℤ) • ·) hc).trans (smul_zero _)
  letI := sections L hL hc
  letI := sections I hI hi
  obtain ⟨a, ha⟩ := exists_ne (0 : Γ(L, ⊤))
  obtain ⟨b, hb⟩ := exists_ne (0 : Γ(I, ⊤))
  letI := hL.toAlgebraicGeometry
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  apply (X.picardClass_eq_zero_iff L hL).2
  exact isTrivial_of_eval_top_ne_zero_of_inverse k s L
    (Stacks.PresheafOfModules.sectionOfTop L.val a) ((Stacks.PresheafOfModules.sectionOfTop_val_top L.val a).trans_ne ha)
    (Stacks.PresheafOfModules.sectionOfTop I.val b) ((Stacks.PresheafOfModules.sectionOfTop_val_top I.val b).trans_ne hb)

end
end FanoThreefolds.PanelE.RamificationPicard

end
