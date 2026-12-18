import FanoThreefolds.PanelEResidualBaseObstruction
import StacksFrontier.AlgebraicGeometry.Blowup.StructureSheafPushforward
import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalCartier
import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
import StacksFrontier.AlgebraicGeometry.DivisorSum.Basic
import MMP.AlgebraicGeometry.Intersection.CurveDegreeProjection
import MMP.AlgebraicGeometry.Positivity.RelativeAmpleExceptionalCurve
import MMP.AlgebraicGeometry.Positivity.RelativelyAmple
import MMP.AlgebraicGeometry.Intersection.CurveDegreeAdditive
import StacksFrontier.AlgebraicGeometry.Blowup.TwistOneExceptionalIdeal
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Proper
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf
import MMP.AlgebraicGeometry.Intersection.Nef
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafComapMap
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.DegreeOneFromPoints
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPullbackCorollaries
import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ContractedDegree
import FanoThreefolds.PanelBRestartBoundCombined
import MMP.AlgebraicGeometry.MMP.Threefold.Basic
import MMP.AlgebraicGeometry.Positivity.NakaiMoishezonKleiman

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance residualBlowupMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The actual complete base ideal pulls back along a morphism whose structure
sheaf pushforward is the structure sheaf. This applies to a point modification
of a normal original variety. -/
theorem fixedCompleteBaseIdeal_pullback_eq {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsIso f.c] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] :
    let L := (Scheme.Modules.pullback f).obj H
    letI := isInvertible_pullbackObj f H
    fixedCompleteBaseIdeal L = (fixedCompleteBaseIdeal H).comap f := by
  let L := (Scheme.Modules.pullback f).obj H
  letI := isInvertible_pullbackObj f H
  have onto : Function.Surjective (pullbackGlobalSections f H) := by
    intro t
    obtain ⟨a,ha⟩ := (Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f H).surjective t
    exact ⟨a,(pullbackGlobalSections_eq_pullbackSectionTop f H a).trans ha⟩
  change (⨆ t : Γ(L,⊤), zeroScheme Y L t) = (⨆ a : Γ(H,⊤), zeroScheme X H a).comap f
  rw [(Scheme.IdealSheafData.map_gc f).l_iSup]
  apply le_antisymm
  · refine iSup_le fun t => ?_
    obtain ⟨a,rfl⟩ := onto t
    exact (Stacks.Divisors.zeroScheme_pullback f H a).le.trans
      (le_iSup (fun b : Γ(H,⊤) => (zeroScheme X H b).comap f) a)
  · refine iSup_le fun a => ?_
    rw [← Stacks.Divisors.zeroScheme_pullback f H a]
    exact le_iSup (zeroScheme Y L) _

/-- A doubled base centre on a normal integral scheme gives a genuine residual
invertible sheaf upstairs. Multiplication by the canonical section of twice
the exceptional divisor is bijective on complete global sections. -/
theorem residualDoubleBlowup_sections {X : Scheme.{u}} [IsNoetherian X] [IsNormal X] [IsIntegral X]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (a : Γ(H,⊤)) (nz : a ≠ 0)
    (I : X.IdealSheafData) (base : ∀ b : Γ(H,⊤), zeroScheme X H b ≤ I^2) :
    let f := blowUpToBase I
    let L := (Scheme.Modules.pullback f).obj H
    let B := (exceptionalIdeal I)^2
    ∃ (N : (blowUp I).Modules) (inv : Stacks.Ample.IsInvertibleModule (blowUp I) N)
      (e : N ⊗ Stacks.Divisors.divisorSheaf B ≅ L),
      Function.Bijective ((fixedResidualMultiply N B ≫ e.hom).app ⊤) := by
  let f := blowUpToBase I
  let L := (Scheme.Modules.pullback f).obj H
  let B := (exceptionalIdeal I)^2
  have hn : I ≠ ⊥ := by
    intro bot
    have i2 : I^2 = ⊥ := by
      rw [bot,← Scheme.IdealSheafData.zero_eq_bot,zero_pow (by decide : 2 ≠ 0)]
    have dz := le_bot_iff.mp ((base a).trans i2.le)
    have off := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H a (genericPoint X)).mp
      (fixedGeneric_nonvanishing H a nz)
    apply off
    change genericPoint X ∈ ((zeroScheme X H a).support : Set X)
    rw [dz,Scheme.IdealSheafData.support_bot]
    exact Set.mem_univ _
  letI : IsIntegral (blowUp I) := isIntegral_blowUp I hn
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal I hn
  letI := isInvertible_pullbackObj f H
  letI eff : Stacks.Divisors.IsEffectiveCartierDivisor B :=
    Stacks.Divisors.isEffectiveCartierDivisor_pow (Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I) 2
  have fixed : fixedCompleteBaseIdeal L ≤ B := by
    rw [fixedCompleteBaseIdeal_pullback_eq f H]
    change (fixedCompleteBaseIdeal H).comap f ≤ (I.comap f)^2
    rw [← Stacks.IdealSheaf.comap_pow]
    exact Scheme.IdealSheafData.comap_mono f (iSup_le base)
  let b := pullbackSectionTop f H a
  have bn : b ≠ 0 := fun h => nz ((Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f H).injective
    (h.trans (pullbackSectionTop_zero f H).symm))
  let t := Stacks.SheafOfModules.sectionsOfTop L b
  obtain ⟨N,invN,⟨e⟩⟩ := exists_fixedResidual_line L t ((Stacks.SheafOfModules.sectionsOfTop_eval_top L b).trans_ne bn) B eff fixed
  letI := invN
  exact ⟨N,invN,e,fixedResidual_sections_bijective N L B fixed e⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For a bounded-dimensional Noetherian space underlying a scheme, a closed base
locus containing no integral curve consists of finitely many points. -/
theorem finiteBase_of_noFixedIntegralCurve {X : Scheme.{u}} [IsNoetherian X] {d : ℕ}
    (dim : topologicalKrullDim X ≤ d) (U : X.Opens)
    (noCurve : ¬ ∃ D : X.IdealSheafData, IsIntegral D.subscheme ∧
      topologicalKrullDim D.subscheme = 1 ∧ (D.support : Set X) ⊆ (U : Set X)ᶜ) :
    (U : Set X)ᶜ.Finite := by
  by_contra infinite
  exact noCurve (exists_integralClosedCurve_in_infiniteClosed dim U.isOpen.isClosed_compl infinite)

/-- A residual system which lifts the complete system on the base has
nonnegative degree on every integral proper curve whose generic point maps
outside the original base locus. -/
theorem residual_degree_nonneg_of_generic_nonvanishing {k : Type u} [Field k]
    {X W C : Scheme.{u}} [IsIntegral C] (p : W ⟶ Spec (.of k)) (f : W ⟶ X)
    (i : C ⟶ W) [IsProper (i ≫ p)] (dim : topologicalKrullDim C ≤ 1)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (N : W.Modules) [Stacks.Ample.IsInvertibleModule W N]
    (μ : N ⟶ (Scheme.Modules.pullback f).obj H)
    (liftSection : ∀ a : Γ(H,⊤), ∃ v : Γ(N,⊤), μ.app ⊤ v = pullbackGlobalSections f H a)
    (avoid : ∃ a : Γ(H,⊤), f (i (genericPoint C)) ∈ nonvanishingOpen X H a) :
    0 ≤ MMP.Mori.degreeOn k p i dim N := by
  obtain ⟨a,ha⟩ := avoid
  obtain ⟨v,hv⟩ := liftSection a
  let L := (Scheme.Modules.pullback f).obj H
  let T := (Scheme.Modules.pullback i).obj N
  letI : Stacks.Ample.IsInvertibleModule W L := isInvertible_pullbackObj f H
  letI : Stacks.Ample.IsInvertibleModule C T := isInvertible_pullbackObj i N
  letI : Stacks.Ample.IsInvertibleModule C ((Scheme.Modules.pullback i).obj L) := isInvertible_pullbackObj i L
  have atW : i (genericPoint C) ∈ nonvanishingOpen W L (pullbackGlobalSections f H a) := by
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact ha
  have atC : genericPoint C ∈ nonvanishingOpen C ((Scheme.Modules.pullback i).obj L)
      (pullbackGlobalSections i L (pullbackGlobalSections f H a)) := by
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact atW
  have nz : pullbackGlobalSections i N v ≠ 0 := by
    intro zero
    have natural := Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality i μ v
    rw [hv,zero,map_zero] at natural
    change genericPoint C ∈ Stacks.Ample.nonvanishingLocus _ _ at atC
    rw [natural, Stacks.Ample.nonvanishingLocus_zero] at atC
    exact atC
  let b := Stacks.SheafOfModules.sectionsOfTop T (pullbackGlobalSections i N v)
  exact invertibleCurveDegree_nonneg_of_eval_top_ne_zero k (i ≫ p) dim T b
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top T _).trans_ne nz)

/-- If the original base locus is finite, a negative-degree curve for the
residual system must map to one closed point of the original scheme. -/
theorem residual_curve_negative_has_closed_point_image {k : Type u} [Field k]
    {X W C : Scheme.{u}} [JacobsonSpace X] [IsIntegral C]
    (p : W ⟶ Spec (.of k)) (f : W ⟶ X) (i : C ⟶ W) [IsProper (i ≫ p)]
    (dim : topologicalKrullDim C ≤ 1) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (N : W.Modules) [Stacks.Ample.IsInvertibleModule W N]
    (μ : N ⟶ (Scheme.Modules.pullback f).obj H)
    (liftSection : ∀ a : Γ(H,⊤), ∃ v : Γ(N,⊤), μ.app ⊤ v = pullbackGlobalSections f H a)
    (finite : (((⨆ a : Γ(H,⊤), nonvanishingOpen X H a) : X.Opens) : Set X)ᶜ.Finite)
    (neg : MMP.Mori.degreeOn k p i dim N < 0) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ Set.range (i ≫ f) = {x} := by
  classical
  let U := ⨆ a : Γ(H,⊤), nonvanishingOpen X H a
  let Z := (U : Set X)ᶜ
  let x := (i ≫ f) (genericPoint C)
  have hx : x ∈ Z := by
    intro inU
    exact (not_lt_of_ge (residual_degree_nonneg_of_generic_nonvanishing p f i dim H N μ
      liftSection (Opens.mem_iSup.mp inU))) neg
  let closed := U.isOpen.isClosed_compl
  letI : Fintype Z := finite.fintype
  letI : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding closed.isClosedEmbedding_subtypeVal
  letI : DiscreteTopology Z := JacobsonSpace.discreteTopology (Set.toFinite _)
  let z : Z := ⟨x,hx⟩
  have pointClosed : IsClosed ({x} : Set X) := by
    simpa only [Set.image_singleton] using
      closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete ({z} : Set Z))
  refine ⟨x,pointClosed,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨genericPoint C,rfl⟩)⟩
  rintro _ ⟨w,rfl⟩
  exact ((genericPoint_specializes w).map (i ≫ f).continuous).mem_closed pointClosed (Set.mem_singleton x)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace RingedSpaceModuleAdjunction
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Mori (degreeOn ProperCurve)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance pointResidualTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem residual_degree_tensor_add {k : Type u} [Field k] {W C : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) (i : C ⟶ W) [IsProper (i ≫ s)] (dc : topologicalKrullDim C ≤ 1)
    (L M : W.Modules) [Stacks.Ample.IsInvertibleModule W L] [Stacks.Ample.IsInvertibleModule W M]
    (N : W.Modules) [Stacks.Ample.IsInvertibleModule W N] (e : L ⊗ M ≅ N) :
    degreeOn k s i dc L + degreeOn k s i dc M = degreeOn k s i dc N := by
  letI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry W.presheaf W.ringCatSheaf.2 L inferInstance
  letI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry W.presheaf W.ringCatSheaf.2 M inferInstance
  let LM : W.Modules := L ⊗ M
  letI : Stacks.Ample.IsInvertibleModule W LM := Stacks.InvertibleBridge.isInvertible_iff.mpr
    (Stacks.SheafOfModules.isInvertible_tensorSheaf W.presheaf W.ringCatSheaf.2 L M)
  exact (MMP.Mori.degreeOn_tensorSheaf k s i dc L M).symm.trans
    (MMP.Mori.degreeOn_eq_of_iso k s i dc e)

/-- Relative ampleness gives positive degree directly on a supplied closed integral
curve mapping to a point. The open lift retains its original immersion. -/
private theorem residual_relative_degree_positive {k : Type u} [Field k] {X W C : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) (f : W ⟶ X) (i : C ⟶ W) [IsClosedImmersion i]
    [IsCurve k (i ≫ s)] [IsProper (i ≫ s)] (dim : topologicalKrullDim C ≤ 1)
    (T : W.Modules) [Stacks.Ample.IsInvertibleModule W T]
    (ample : MMP.Mori.IsRelativelyAmple f T) (y : X) (point : Set.range (i ≫ f) = {y}) :
    0 < degreeOn k s i dim T := by
  obtain ⟨V,_,hy,localAmple⟩ := ample y
  let U := f ⁻¹ᵁ V
  have within : Set.range i ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι]
    have h : (i ≫ f) z ∈ ({y} : Set X) := point ▸ (show (i ≫ f) z ∈ Set.range (i ≫ f) from ⟨z,rfl⟩)
    change (i ≫ f) z ∈ V
    rw [Set.mem_singleton_iff.mp h]
    exact hy
  let j := IsOpenImmersion.lift U.ι i within
  have hj : j ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (j ≫ U.ι) := by rw [hj]; infer_instance
  letI : IsClosedImmersion j := IsClosedImmersion.of_comp j U.ι
  let M := (modulePullback U.ι.toLRSHom.toShHom).obj T
  letI : SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2 M :=
    Stacks.RingedSpace.modulePullback_isInvertible_algebraicGeometry U.ι.toLRSHom.toShHom _ inferInstance
  have Mample : Scheme.Modules.IsAmple U.toScheme M :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).mpr localAmple
  letI := MMP.Mori.isInvertible_pullback_obj j M
  let e : (Scheme.Modules.pullback j).obj M ≅ (Scheme.Modules.pullback i).obj T :=
    (Scheme.Modules.pullback j).mapIso ((AlgebraicGeometry.modulePullbackIsoSchemePullback U.ι).app T) ≪≫
      (Scheme.Modules.pullbackComp j U.ι).app T ≪≫ (Scheme.Modules.pullbackCongr hj).app T
  rw [MMP.Mori.degreeOn_eq_invertibleCurveDegree, ← invertibleCurveDegree_eq_of_iso k _ _ e]
  exact invertibleCurveDegree_pos_of_isAmple_of_isCurve k (i ≫ s) dim _
    (isAmple_pullback_of_isFinite j M Mample)

/-- On a contracted integral proper curve the degree of the residual line
is twice the degree of the relatively ample exceptional ideal. -/
theorem residual_double_degree_on_contracted {k : Type u} [Field k]
    {X : Scheme.{u}} [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (I : X.IdealSheafData)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (N : (blowUp I).Modules) [Stacks.Ample.IsInvertibleModule (blowUp I) N]
    (e : N ⊗ Stacks.Divisors.divisorSheaf ((exceptionalIdeal I)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase I)).obj H)
    {C : Scheme.{u}} [IsIntegral C] (i : C ⟶ blowUp I) [IsClosedImmersion i]
    [IsProper (i ≫ blowUpToBase I ≫ p)] (dim : topologicalKrullDim C = 1)
    (point : ∃ y : X, Set.range (i ≫ blowUpToBase I) = {y}) :
    0 < degreeOn k (blowUpToBase I ≫ p) i dim.le N := by
  let f := blowUpToBase I
  let s := f ≫ p
  let W := blowUp I
  let E := exceptionalIdeal I
  let T := blowUpTwist I 1
  let K := Stacks.Divisors.divisorSheaf E
  let K₂ := Stacks.Divisors.divisorSheaf (E^2)
  let L := (Scheme.Modules.pullback f).obj H
  let O := SheafOfModules.unit W.ringCatSheaf
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI : Stacks.Divisors.IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow inferInstance 2
  letI : Stacks.Ample.IsInvertibleModule W K := Stacks.Divisors.isInvertible_divisorSheaf E
  letI : Stacks.Ample.IsInvertibleModule W K₂ := Stacks.Divisors.isInvertible_divisorSheaf (E^2)
  letI : Stacks.Ample.IsInvertibleModule W T := isInvertibleModule_blowUpTwist I 1
  letI : Stacks.Ample.IsInvertibleModule W L := isInvertible_pullbackObj f H
  letI : Stacks.Ample.IsInvertibleModule W O := Stacks.SheafOfModules.isInvertible_unit _ _
  letI : IsProper f := isProper_blowUpToBase I
  letI : IsProper s := inferInstanceAs (IsProper (f ≫ p))
  letI : IsCurve k (i ≫ s) := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := dim }
  letI : IsProper ((i ≫ f) ≫ p) := by
    rw [Category.assoc]
    infer_instance
  letI : IsCurve k ((i ≫ f) ≫ p) := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := dim }
  have finite : I.IsFiniteType := fun U =>
    have := IsLocallyNoetherian.component_noetherian U
    Ideal.fg_of_isNoetherianRing _
  obtain ⟨y,hy⟩ := point
  have positive : 0 < degreeOn k s i dim.le T :=
    residual_relative_degree_positive s f i dim.le T
      (MMP.Mori.IsRelativelyAmple.of_stacks f T (isRelativelyAmple_blowUpTwist I finite)) y hy
  have degL : degreeOn k s i dim.le L = 0 :=
    (MMP.Mori.degreeOn_pullback_eq_degreeOn_comp s p f i rfl dim.le H).trans
      (MMP.Mori.degreeOn_eq_zero_of_range_eq_singleton p (i ≫ f) H ⟨y,hy⟩)
  have degO : degreeOn k s i dim.le O = 0 :=
    invertibleCurveDegree_eq_zero_of_iso_unit k (i ≫ s) dim.le _ (Scheme.Modules.pullbackUnitIso i)
  let duality : T ⊗ K ≅ O := whiskerRightIso (twistOneIsoExceptionalIdealModule I) K ≪≫
    Stacks.Divisors.invertibleSheafPairing' E
  let twice : K ⊗ K ≅ K₂ := (Stacks.Divisors.invertibleSheafSumIso E E) ≪≫
    eqToIso (congrArg Stacks.Divisors.divisorSheaf (pow_two E).symm)
  have d₁ := residual_degree_tensor_add s i dim.le T K O duality
  have d₂ := residual_degree_tensor_add s i dim.le K K K₂ twice
  have d₃ := residual_degree_tensor_add s i dim.le N K₂ L e
  change 0 < degreeOn k s i dim.le N
  linarith only [positive,degL,degO,d₁,d₂,d₃]

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance pointNefTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- On the actual blowup the residual square-divided complete linear system
with finite original base has nef underlying invertible sheaf. -/
theorem residualDoubleBlowup_isNef {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k)) [IsProper p] (I : X.IdealSheafData)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (finite : (((⨆ a : Γ(H,⊤), nonvanishingOpen X H a) : X.Opens) : Set X)ᶜ.Finite)
    (N : (blowUp I).Modules) [Stacks.Ample.IsInvertibleModule (blowUp I) N]
    (e : N ⊗ Stacks.Divisors.divisorSheaf ((exceptionalIdeal I)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase I)).obj H)
    (onto : Function.Surjective ((fixedResidualMultiply N ((exceptionalIdeal I)^2) ≫ e.hom).app ⊤)) :
    MMP.Mori.IsNef k (blowUpToBase I ≫ p) N := by
  intro C i _ _ _ dim
  by_contra! neg
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  let f := blowUpToBase I
  let μ := fixedResidualMultiply N ((exceptionalIdeal I)^2) ≫ e.hom
  obtain ⟨y,_,rangeY⟩ := residual_curve_negative_has_closed_point_image (f ≫ p) f i dim.le H N μ
    (fun a => onto (pullbackGlobalSections f H a)) finite neg
  exact (not_lt_of_ge (residual_double_degree_on_contracted p I H N e i dim ⟨y,rangeY⟩).le) neg

/-- In the doubled-point alternative for an original prime Fano threefold
without a fixed integral curve, the twice-exceptional residual line exists
on its actual point blowup and is nef, with all original sections lifted. -/
theorem anticanonicalDoubledPoint_has_nef_residual
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProjectiveVariety k p] [Smooth p] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle p)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible p dim
    let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    let U := ⨆ a : Γ(A,⊤), nonvanishingOpen X A a
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber p = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ e : X.picardGroup, X.picardClass A h = r • e} 1 →
    (¬ ∃ C : X.IdealSheafData, IsIntegral C.subscheme ∧ topologicalKrullDim C.subscheme = 1 ∧
      (C.support : Set X) ⊆ (U : Set X)ᶜ) →
    ∀ (x : X) (hx : IsClosed ({x} : Set X)),
      let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},hx⟩ : Closeds X)
      (∀ a : Γ(A,⊤), zeroScheme X A a ≤ I^2) →
      ∃ (N : (blowUp I).Modules) (hN : Stacks.Ample.IsInvertibleModule (blowUp I) N),
        letI := hN
        ∃ e : N ⊗ Stacks.Divisors.divisorSheaf ((exceptionalIdeal I)^2) ≅
              (Scheme.Modules.pullback (blowUpToBase I)).obj A,
          Function.Bijective ((fixedResidualMultiply N ((exceptionalIdeal I)^2) ≫ e.hom).app ⊤) ∧
            MMP.Mori.IsNef k (blowUpToBase I ≫ p) N := by
  let A := sheafDual (canonicalBundle p)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible p dim
  let U := ⨆ a : Γ(A,⊤), nonvanishingOpen X A a
  refine fun amp rho idx noCurve x hx base => ?_
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},hx⟩ : Closeds X)
  letI : IsIntegral X := (inferInstance : IsVariety k p).toIsIntegral
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field p)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := {}
  obtain ⟨t,_,nz,_⟩ := exists_anticanonicalRegularPair p dim amp rho idx
  obtain ⟨N,invN,e,bij⟩ := residualDoubleBlowup_sections A (t.eval (op ⊤)) nz I base
  letI := invN
  exact ⟨N,invN,e,bij,residualDoubleBlowup_isNef p I A
    (finiteBase_of_noFixedIntegralCurve (d := 3) dim.le U noCurve) N e bij.surjective⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Mori (degreeOn)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance fixedImageTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private theorem fixedImage_degree_positive {k : Type u} [Field k] {X C : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (φ : C ⟶ X) [IsCurve k (φ ≫ p)]
    [IsProper (φ ≫ p)] (d : topologicalKrullDim C ≤ 1)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (amp : Scheme.Modules.IsAmple X H)
    (nc : ¬ ∃ y : X, Set.range φ = {y}) : 0 < degreeOn k p φ d H := by
  letI : IsProper φ := IsProper.of_comp φ p
  letI : IsCurve k (φ.imageι ≫ p) := MMP.Mori.isCurve_imageι_comp p φ nc
  letI : IsProper (φ.imageι ≫ p) := isProper_imageι_comp φ p
  letI : IsFinite φ.toImage := isFinite_of_not_constant k (φ ≫ p) (φ.imageι ≫ p)
    φ.toImage (by rw [← Category.assoc,φ.toImage_imageι]) (MMP.Mori.not_exists_toImage_eq φ nc)
  letI : IsFinite φ := φ.toImage_imageι ▸ (inferInstance : IsFinite (φ.toImage ≫ φ.imageι))
  rw [MMP.Mori.degreeOn_eq_invertibleCurveDegree]
  exact invertibleCurveDegree_pos_of_isAmple_of_isCurve k (φ ≫ p) d _
    (isAmple_pullback_of_isFinite φ H amp)

private theorem fixedImage_degree_zero_off_divisor {k : Type u} [Field k] {W C : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) (i : C ⟶ W) [IsProper (i ≫ s)] (d : topologicalKrullDim C ≤ 1)
    (E : W.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor E]
    (off : ∀ y : C, i y ∉ E.support) : degreeOn k s i d (Stacks.Divisors.divisorSheaf E) = 0 := by
  have trivial : E.comap i = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    apply Closeds.ext
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact off
  letI : Stacks.Divisors.IsPullbackDefined i E := by
    change Stacks.Divisors.IsEffectiveCartierDivisor (E.comap i)
    rw [trivial]
    exact Stacks.Divisors.isEffectiveCartierDivisor_top
  let e : (Scheme.Modules.pullback i).obj (Stacks.Divisors.divisorSheaf E) ≅
      SheafOfModules.unit C.ringCatSheaf :=
    Stacks.Divisors.invertibleSheafPullbackIso i E ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf trivial) ≪≫
      Stacks.Divisors.invertibleSheafTopIsoUnit
  exact invertibleCurveDegree_eq_zero_of_iso_unit k (i ≫ s) d _ e

/-- A curve of negative residual degree maps onto an integral original fixed curve
meeting the blowup centre. On its actual lift the pulled-back ample degree is strictly
smaller than twice the exceptional degree. No finiteness of the base locus is assumed. -/
theorem residualDouble_negative_curve_fixed_image {k : Type u} [Field k]
    {X : Scheme.{u}} [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (I : X.IdealSheafData) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (amp : Scheme.Modules.IsAmple X H)
    (N : (blowUp I).Modules) [Stacks.Ample.IsInvertibleModule (blowUp I) N]
    (e : N ⊗ Stacks.Divisors.divisorSheaf ((exceptionalIdeal I)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase I)).obj H)
    (μ : N ⟶ (Scheme.Modules.pullback (blowUpToBase I)).obj H)
    (liftSection : ∀ a : Γ(H,⊤), ∃ v : Γ(N,⊤), μ.app ⊤ v = pullbackGlobalSections (blowUpToBase I) H a)
    {C : Scheme.{u}} [IsIntegral C] (i : C ⟶ blowUp I) [IsClosedImmersion i]
    [IsProper (i ≫ blowUpToBase I ≫ p)] (dim : topologicalKrullDim C = 1)
    (neg : degreeOn k (blowUpToBase I ≫ p) i dim.le N < 0) :
    let φ := i ≫ blowUpToBase I
    IsIntegral φ.image ∧ topologicalKrullDim φ.image = 1 ∧
      (φ.ker.support : Set X) ⊆ (((⨆ a : Γ(H,⊤), nonvanishingOpen X H a) : X.Opens) : Set X)ᶜ ∧
      (∃ y : C, φ y ∈ I.support) ∧
      0 < degreeOn k p φ dim.le H ∧
      degreeOn k p φ dim.le H <
        2 * degreeOn k (blowUpToBase I ≫ p) i dim.le (Stacks.Divisors.divisorSheaf (exceptionalIdeal I)) := by
  classical
  let f := blowUpToBase I
  let φ := i ≫ f
  let s := f ≫ p
  let E := exceptionalIdeal I
  let K := Stacks.Divisors.divisorSheaf E
  let D := Stacks.Divisors.divisorSheaf (E^2)
  let L := (Scheme.Modules.pullback f).obj H
  let U := ⨆ a : Γ(H,⊤), nonvanishingOpen X H a
  letI : IsProper (φ ≫ p) := by change IsProper ((i ≫ f) ≫ p); rw [Category.assoc]; infer_instance
  letI : IsProper φ := IsProper.of_comp φ p
  letI : IsCurve k (φ ≫ p) := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := dim }
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI : Stacks.Divisors.IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow inferInstance 2
  letI : Stacks.Ample.IsInvertibleModule _ K := Stacks.Divisors.isInvertible_divisorSheaf E
  letI : Stacks.Ample.IsInvertibleModule _ D := Stacks.Divisors.isInvertible_divisorSheaf (E^2)
  letI : Stacks.Ample.IsInvertibleModule _ L := isInvertible_pullbackObj f H
  have nc : ¬ ∃ y : X, Set.range φ = {y} := fun h =>
    (not_lt_of_ge (residual_double_degree_on_contracted p I H N e i dim h).le) neg
  letI : IsCurve k (φ.imageι ≫ p) := MMP.Mori.isCurve_imageι_comp p φ nc
  have fixedGeneric : φ (genericPoint C) ∉ U := fun h =>
    (not_lt_of_ge (residual_degree_nonneg_of_generic_nonvanishing s f i dim.le H N μ
      liftSection (Opens.mem_iSup.mp h))) neg
  have fixedImage : (φ.ker.support : Set X) ⊆ (U : Set X)ᶜ := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    change Set.range φ.imageι ⊆ _
    rw [MMP.Mori.range_imageι_eq_range p φ]
    rintro _ ⟨y,rfl⟩
    exact ((genericPoint_specializes y).map φ.continuous).mem_closed U.isOpen.isClosed_compl fixedGeneric
  have pos := fixedImage_degree_positive p φ dim.le H amp nc
  let twice : K ⊗ K ≅ D := Stacks.Divisors.invertibleSheafSumIso E E ≪≫
    eqToIso (congrArg Stacks.Divisors.divisorSheaf (pow_two E).symm)
  have d₂ := residual_degree_tensor_add s i dim.le K K D twice
  have d₃ := residual_degree_tensor_add s i dim.le N D L e
  have proj : degreeOn k s i dim.le L = degreeOn k p φ dim.le H :=
    MMP.Mori.degreeOn_pullback_eq_degreeOn_comp s p f i rfl dim.le H
  have bound : degreeOn k p φ dim.le H < 2 * degreeOn k s i dim.le K := by
    change degreeOn k s i dim.le N < 0 at neg
    change degreeOn k s i dim.le K + degreeOn k s i dim.le K = degreeOn k s i dim.le D at d₂
    change degreeOn k s i dim.le N + degreeOn k s i dim.le D = degreeOn k s i dim.le L at d₃
    omega
  refine ⟨inferInstance,IsCurve.topologicalKrullDim_eq_one (f := φ.imageι ≫ p),fixedImage,?_,pos,bound⟩
  by_contra! off
  have offE (y : C) : i y ∉ E.support := by
    change i y ∉ (I.comap f).support
    rw [Scheme.IdealSheafData.support_comap]
    exact off y
  have zero : degreeOn k s i dim.le K = 0 := fixedImage_degree_zero_off_divisor s i dim.le E offE
  omega

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open MMP.Mori (degreeOn)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance pointCurveTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

private theorem fixedPointIdeal_pullback_closed {X B : Scheme.{u}}
    (j : B ⟶ X) [IsClosedImmersion j] (x : X) (closed : IsClosed ({x} : Set X))
    (b : B) (closedB : IsClosed ({b} : Set B)) (jb : j b = x) :
    (Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)).comap j =
      Scheme.IdealSheafData.vanishingIdeal (⟨{b},closedB⟩ : Closeds B) := by
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨{b},closedB⟩ : Closeds B)
  have sent : J.map j = Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X) := by
    change (Scheme.IdealSheafData.vanishingIdeal (⟨{b},closedB⟩ : Closeds B)).map j = _
    rw [Scheme.IdealSheafData.map_vanishingIdeal]
    congr 1
    apply Closeds.ext
    change closure (j '' ({b} : Set B)) = {x}
    rw [Set.image_singleton,jb,closed.closure_eq]
  rw [←sent,Scheme.IdealSheafData.comap_map_of_isClosedImmersion]

/-- For a curve on the blowup whose integral image is smooth at the centre, the
exceptional intersection is exactly the field degree of the map onto that image.
The statement includes all polarizations via the same curve projection formula. -/
theorem pointBlowup_curve_degrees_at_smooth_image_point
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X B C : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (j : B ⟶ X) [IsClosedImmersion j]
    [IsCurve k (j ≫ p)] (b : B) (closedB : IsClosed ({b} : Set B))
    (smooth : InfinitesimalLifting.SmoothAt (j ≫ p) b) (x : X) (closed : IsClosed ({x} : Set X))
    (jb : j b = x) :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let f := blowUpToBase I
    ∀ (i : C ⟶ blowUp I) [IsProper (i ≫ f ≫ p)] [IsCurve k (i ≫ f ≫ p)]
      (h : C ⟶ B) (_ : h ≫ j = i ≫ f) (_ : ¬ ∃ a : B, ∀ c : C, h c = a),
      let dC := (IsCurve.topologicalKrullDim_eq_one (f := i ≫ f ≫ p)).le
      let dB := (IsCurve.topologicalKrullDim_eq_one (f := j ≫ p)).le
      ∃ n : ℤ, 0 < n ∧
        degreeOn k (f ≫ p) i dC (Stacks.Divisors.divisorSheaf (exceptionalIdeal I)) = n ∧
        ∀ (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
          degreeOn k (f ≫ p) i dC ((Scheme.Modules.pullback f).obj H) =
            n * degreeOn k p j dB H ∧
          ∀ (N : (blowUp I).Modules) [Stacks.Ample.IsInvertibleModule (blowUp I) N],
            (N ⊗ Stacks.Divisors.divisorSheaf ((exceptionalIdeal I)^2) ≅ (Scheme.Modules.pullback f).obj H) →
            degreeOn k (f ≫ p) i dC N = n * (degreeOn k p j dB H - 2) := by
  intro I f i hpr hc h tri nc dC dB
  let q := i ≫ f ≫ p
  let v := j ≫ p
  letI : IsProper q := hpr
  letI : IsCurve k q := hc
  letI : IsProper v := inferInstanceAs (IsProper (j ≫ p))
  letI : IsCurve k v := inferInstanceAs (IsCurve k (j ≫ p))
  have overK : h ≫ v = q := by
    change h ≫ j ≫ p = i ≫ f ≫ p
    rw [← Category.assoc,tri,Category.assoc]
  letI : IsDominant h := isDominant_of_not_constant k q v h nc
  letI : LocallyOfFiniteType h := locallyOfFiniteType_of_isCurve_comp k q v h overK
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨{b},closedB⟩ : Closeds B)
  let E := exceptionalIdeal I
  letI : Stacks.Divisors.IsEffectiveCartierDivisor J :=
    isEffectiveCartierDivisor_vanishingIdeal_of_smoothAt k v closedB smooth
  let pointBundle := Stacks.Divisors.divisorSheaf J
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI : Stacks.Divisors.IsPullbackDefined h J :=
    Stacks.Divisors.isPullbackDefined_of_isDominant h J inferInstance
  have ideals : E.comap i = J.comap h := by
    change (I.comap f).comap i = _
    rw [← Scheme.IdealSheafData.comap_comp,← tri,Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun D : B.IdealSheafData => D.comap h)
      (fixedPointIdeal_pullback_closed j x closed b closedB jb)
  letI : Stacks.Divisors.IsPullbackDefined i E := by
    change Stacks.Divisors.IsEffectiveCartierDivisor (E.comap i)
    rw [ideals]
    infer_instance
  let cmp : (Scheme.Modules.pullback i).obj (Stacks.Divisors.divisorSheaf E) ≅
      (Scheme.Modules.pullback h).obj pointBundle :=
    Stacks.Divisors.invertibleSheafPullbackIso i E ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf ideals) ≪≫
      (Stacks.Divisors.invertibleSheafPullbackIso h J).symm
  letI : Stacks.Ample.IsInvertibleModule B pointBundle := Stacks.Divisors.isInvertible_divisorSheaf J
  have degB : invertibleCurveDegree k v dB pointBundle = 1 := by
    have a := invertibleCurveDegree_modulesInvertibleSheaf_vanishingIdeal_singleton v dB closedB
    have z := finrank_residueField_of_isClosed v b closedB
    exact a.trans (by exact_mod_cast z)
  have degreeE : degreeOn k (f ≫ p) i dC (Stacks.Divisors.divisorSheaf E) = (degreeOver h : ℤ) := by
    change invertibleCurveDegree k q dC _ = _
    rw [invertibleCurveDegree_eq_of_iso k q dC cmp,
      invertibleCurveDegree_pullback_eq_degreeOver_mul k q v h overK nc pointBundle,degB,mul_one]
  refine ⟨(degreeOver h : ℤ), Int.natCast_pos.mpr (degreeOver_pos_of_not_constant k q v h overK nc), degreeE, ?_⟩
  intro H invH
  let P := (Scheme.Modules.pullback j).obj H
  letI : Stacks.Ample.IsInvertibleModule B P := isInvertible_pullbackObj j H
  let e : (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback f).obj H) ≅
      (Scheme.Modules.pullback h).obj P :=
    (Scheme.Modules.pullbackComp i f).app H ≪≫ (Scheme.Modules.pullbackCongr tri.symm).app H ≪≫
      ((Scheme.Modules.pullbackComp h j).app H).symm
  let L := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule _ L := isInvertible_pullbackObj f H
  have degreeL : degreeOn k (f ≫ p) i dC L = (degreeOver h : ℤ) * degreeOn k p j dB H := by
    change invertibleCurveDegree k q dC _ = _ * invertibleCurveDegree k v dB P
    exact (invertibleCurveDegree_eq_of_iso k q dC e).trans
      (invertibleCurveDegree_pullback_eq_degreeOver_mul k q v h overK nc P)
  refine ⟨degreeL, ?_⟩
  intro N invN eN
  let K := Stacks.Divisors.divisorSheaf E
  let D := Stacks.Divisors.divisorSheaf (E^2)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow inferInstance 2
  letI : Stacks.Ample.IsInvertibleModule _ K := Stacks.Divisors.isInvertible_divisorSheaf E
  letI : Stacks.Ample.IsInvertibleModule _ D := Stacks.Divisors.isInvertible_divisorSheaf (E^2)
  let twice : K ⊗ K ≅ D := Stacks.Divisors.invertibleSheafSumIso E E ≪≫
    eqToIso (congrArg Stacks.Divisors.divisorSheaf (pow_two E).symm)
  have d₂ := residual_degree_tensor_add (f ≫ p) i dC K K D twice
  have d₃ := residual_degree_tensor_add (f ≫ p) i dC N D L eN
  change degreeOn k (f ≫ p) i dC K = (degreeOver h : ℤ) at degreeE
  rw [mul_sub]
  linarith only [degreeE,degreeL,d₂,d₃]

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE

/-- The integral Picard sum of an ample line and a nef line is ample over the
original field. All intersections in the argument are taken on actual integral
closed subschemes of the projective variety. -/
theorem pointAmpleNef {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] (P N L : X.Modules)
    [p : Stacks.Ample.IsInvertibleModule X P] [n : Stacks.Ample.IsInvertibleModule X N]
    [l : Stacks.Ample.IsInvertibleModule X L] (a : Scheme.Modules.IsAmple X P)
    (nef : MMP.Mori.IsNef k s N)
    (sum : X.picardClass L l = X.picardClass P p + X.picardClass N n) :
    Scheme.Modules.IsAmple X L := by
  classical
  apply (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).2
  apply MMP.Mori.isAmple_of_sheafSelfIntersectionNumber_pos_of_dim_pos k s
    ((isProjectiveVariety_iff_isProjective k s).1 inferInstance) L
  intro Z i _ _ d hd _
  let B := picardIntersection k s i d hd.le
  let m : Fin d → X.picardGroup := fun _ => X.picardClass N n
  let h : Fin d → X.picardGroup := fun _ => X.picardClass P p
  have add : (fun _ : Fin d => X.picardClass L l) = m+h := by
    funext j
    exact sum.trans (add_comm _ _)
  have positive : 0 < B h := by
    calc
      0 < intersectionNumber k s i d hd.le (fun _ => P) := selfIntersectionNumber_pos k s i d hd P a
      _ = B h := (picardIntersection_picardClass k s i d hd.le (fun _ => P)).symm
  have nonnegative (T : Finset (Fin d)) : 0 ≤ B (T.piecewise m h) := by
    let F : Fin d → X.Modules := T.piecewise (fun _ => N) (fun _ => P)
    letI : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F j) := by
      intro j
      by_cases hj : j ∈ T
      · simpa [F,Finset.piecewise,hj] using n
      · simpa [F,Finset.piecewise,hj] using p
    have classes : T.piecewise m h = fun j => X.picardClass (F j) (inferInstance) := by
      funext j
      by_cases hj : j ∈ T <;> simp [m,h,F,Finset.piecewise,hj]
    have eqn : B (T.piecewise m h) = intersectionNumber k s i d hd.le F :=
      (congrArg B classes).trans (picardIntersection_picardClass k s i d hd.le F)
    rw [eqn]
    refine MMP.Threefold.Mori.intersectionNumber_nonneg_of_isAmple_of_forall_eq_or_eq k s N P
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X P).1 a) ?_ i d hd.le F ?_
    · intro j W t _ _ dim
      have hw := MMP.Mori.sheafSelfIntersectionNumber_nonneg_of_isNef k s inferInstance N nef W t dim
      simpa only [MMP.Mori.sheafSelfIntersectionNumber,
        MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber] using hw
    · intro j
      by_cases hj : j ∈ T <;> simp [F,Finset.piecewise,hj]
  have lower : B ((∅ : Finset (Fin d)).piecewise m h) ≤
      ∑ T : Finset (Fin d), B (T.piecewise m h) :=
    Finset.single_le_sum (fun T _ => nonnegative T) (Finset.mem_univ ∅)
  unfold MMP.Mori.sheafSelfIntersectionNumber
  rw [MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber,
    ← picardIntersection_picardClass k s i d hd.le (fun _ => L)]
  change 0 < B (fun _ => X.picardClass L l)
  rw [add,B.map_add_univ]
  exact lt_of_lt_of_le positive (by simpa using lower)

end FanoThreefolds.PanelE

end

