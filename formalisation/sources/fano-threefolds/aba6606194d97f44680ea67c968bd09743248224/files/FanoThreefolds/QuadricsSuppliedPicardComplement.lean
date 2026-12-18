import FanoThreefolds.CubicPicardAdic
import FanoThreefolds.QuadricsSuppliedFirst
import FanoThreefolds.QuadricsConstructionSections
import FanoThreefolds.CubicPicardAlgebraization
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Cohomology.ModuleComparison
open Stacks.Picard (ofScheme picardRepresentative)
open Stacks.Coherent (IdealPowerStageModules idealPowerStageSucc)
universe u
namespace FanoThreefolds

attribute [local implicit_reducible] TopCat.Sheaf structureSheafRing SheafOfModules.toSheaf
attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

/-- Vanishing of the three intermediate derived section groups of every
invertible sheaf on an ambient scheme. -/
def PicardIntermediateVanishing (P : Scheme.{u}) : Prop :=
  ∀ L : P.Modules, Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf L →
    ∀ q : ℕ, 1 ≤ q → q ≤ 3 → IsZero (((Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q).obj L)

/-- The two obstruction groups of an effective Cartier divisor vanish under
intermediate vanishing in the ambient scheme. This applies also to its multiples. -/
theorem quadrics_cartier_structure_vanishes {P : Scheme.{u}}
    (h : PicardIntermediateVanishing P) (D : P.IdealSheafData)
    (hd : Stacks.Divisors.IsEffectiveCartierDivisor D) (q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 2) :
    IsZero (Hgroup D.subscheme.ringCatSheaf ⊤ q (_root_.SheafOfModules.unit D.subscheme.ringCatSheaf)) := by
  let I := Stacks.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom
  let O := _root_.SheafOfModules.unit P.ringCatSheaf
  have hI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry P.presheaf P.ringCatIsSheaf I hd
  have hO := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry P.presheaf P.ringCatIsSheaf O
    (Stacks.Ample.isInvertibleModule_unit P)
  apply (Stacks.Cohomology.ClosedImmersion.isZero_hgroup_iff_pushforward D.subschemeι _ q).2
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup P.ringCatSheaf ⊤ q _).1
  let i := D.subschemeι
  let g := _root_.SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)
  let S₀ : ShortComplex (_root_.SheafOfModules.{u} (structureSheafRing P.toSheafedSpace)) :=
    ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  let S : ShortComplex P.Modules := S₀
  have seq : S.ShortExact := Stacks.Cohomology.AmpleH1.shortExact_idealSheaf i
  exact Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_X₃ seq
    (Stacks.Cohomology.sectionsFunctor P ⊤) q
    (h O hO q hq (by omega)) (h I hI (q+1) (by omega) (by omega))

/-- Every invertible class on the divisor lifts to a compatible system of actual
coherent finite locally free modules on all its infinitesimal neighbourhoods. -/
theorem quadrics_picard_lift_tower {P : Scheme.{u}} [IsLocallyNoetherian P]
    (h : PicardIntermediateVanishing P) (D : P.IdealSheafData)
    (hd : Stacks.Divisors.IsEffectiveCartierDivisor D) (c₀ : ofScheme (D ^ (0 + 1)).subscheme) :
    ∃ M : IdealPowerStageModules D, (∀ n, Scheme.Modules.IsFiniteLocallyFree (M.obj n)) ∧
      Nonempty (M.obj 0 ≅ (picardRepresentative _ c₀).obj) := by
  let tower := idealPowerThickeningTower D
  have obstruction (n : ℕ) := thickening_picard_obstruction_zero (tower.hom n) (tower.isFirstOrderThickening n)
    (quadrics_cartier_structure_vanishes h _ (Stacks.Divisors.isEffectiveCartierDivisor_pow hd _) 1 (by decide) (by decide))
    (quadrics_cartier_structure_vanishes h _ (Stacks.Divisors.isEffectiveCartierDivisor_pow hd _) 2 (by decide) (by decide))
  obtain ⟨c, hzero, compatible⟩ := Stacks.PuncturedSpectrumPicard.exists_isCompatiblePullback tower obstruction c₀
  subst c₀
  let line (n : ℕ) : (D ^ (n+1)).subscheme.Modules := (picardRepresentative _ (c n)).obj
  have inv (n : ℕ) := (picardRepresentative _ (c n)).property
  have iso (n : ℕ) : Nonempty ((Scheme.Modules.pullback (idealPowerStageSucc D n)).obj (line (n+1)) ≅ line n) :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _
      (Stacks.RingedSpace.modulePullback_isInvertible_of (idealPowerStageSucc D n).toLRSHom.toShHom _
        (inv (n+1))) (inv n)).1
      ((compatible n).trans (Stacks.Picard.classOf_picardRepresentative _ (c n)).symm)
  let M : IdealPowerStageModules D := {
    obj := line
    isCoherent n := @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible
      (D ^ (n+1)).subscheme (isLocallyNoetherian_of_isClosedImmersion (D ^ (n+1)).subschemeι)
      (line n) (inv n)
    transitionIso n := (iso n).some }
  refine ⟨M, ?_, ⟨Iso.refl _⟩⟩
  intro n
  let Y := (D ^ (n+1)).subscheme
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (line n) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (inv n)
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (line n) 1 :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible Y (line n)
  exact (Scheme.Modules.isFiniteLocallyFree_iff _).2
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (line n) 1)

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveSpace.Cohomology
open Stacks.Picard (ofScheme schemePullbackClass pullbackClass_classOf)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

theorem quadrics_five_serre_factorial (k : Type u) [Field k] :
    let P := AlgebraicGeometry.Proj (polyGrading k 5)
    letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 5)
    (∀ n, HasPropertySk P n) ∧ topologicalKrullDim P = 5 ∧
      ∀ x : P, UniqueFactorizationMonoid (P.presheaf.stalk x) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 5)
  have reg (x : P) : IsRegularLocalRing (P.presheaf.stalk x) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.isRegularLocalRing_stalk_proj k 5 x
  have cm : IsCohenMacaulay P := by
    apply ((isCohenMacaulay_tfae_stalk P).out 1 2).2
    refine ⟨inferInstance, fun x => ?_⟩
    letI := reg x
    exact ⟨inferInstance, IsRegularLocalRing.isCohenMacaulayLocalRing _⟩
  refine ⟨(isCohenMacaulay_iff_forall_hasPropertySk P).1 cm,
    (Stacks.ProjectiveSpace.topologicalKrullDim_proj k (Fin 6)).trans (by norm_num), ?_⟩
  intro x
  letI := reg x
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

theorem quadrics_twistTwo_ample (k : Type u) [Field k] :
    let P := AlgebraicGeometry.Proj (polyGrading k 5)
    letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) (2 : ℤ)
    Scheme.Modules.IsAmple P (twistingSheaf (polyGrading k 5) (2 : ℤ)) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 5)
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (T n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 5) cover n
  obtain ⟨e⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    (polyGrading k 5) cover 2
  let pow := Stacks.Ample.tensorPowModule P (T 1) 2
  letI : Stacks.Ample.IsInvertibleModule P pow := Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) 2
  have pos := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P)
    (T 1) 2 (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 5)
  exact Scheme.Modules.isAmple_of_iso e ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P pow).2 pos)

theorem quadrics_first_divisor_ample {k : Type u} [Field k] (F : polyGrading k 5 2) (hF : F.val ≠ 0) :
    letI := quadrics_first_cartier F hF
    Scheme.Modules.IsAmple _ (Stacks.Divisors.divisorSheaf (quadricIdeal k F)) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let L : P.Modules := twistingSheaf (polyGrading k 5) 2
  letI : Stacks.Ample.IsInvertibleModule P L := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) 2
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 5
  letI := quadrics_first_cartier F hF
  let g := degreeSection (polyGrading k 5) 2 F
  let t := Stacks.PresheafOfModules.sectionOfTop L.val g
  have ht : t.eval (op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) L t (ht.trans_ne (degreeSection_ne_zero k 5 2 F hF))
  have eqD : zeroScheme P L (t.eval (op ⊤)) = quadricIdeal k F := congrArg (zeroScheme P L) ht
  exact Scheme.Modules.isAmple_of_iso (invertibleSheafIsoZeroSchemeOfIsRegularSection L t reg ≪≫
    eqToIso (congrArg Stacks.Divisors.divisorSheaf eqD)) (quadrics_twistTwo_ample k)

theorem quadrics_second_divisor_ample {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) :
    let Q := quadricIdeal k F
    let D := (quadricIdeal k G).comap Q.subschemeι
    letI := quadrics_second_cartier F G reg
    Scheme.Modules.IsAmple Q.subscheme (Stacks.Divisors.divisorSheaf D) := by
  intro Q D
  let i := Q.subschemeι
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let T : P.Modules := twistingSheaf (polyGrading k 5) 2
  let L := quadricsTwist i 2
  letI : Stacks.Ample.IsInvertibleModule P T := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) 2
  letI : Stacks.Ample.IsInvertibleModule Q.subscheme L := isInvertible_pullbackObj i T
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := quadrics_second_cartier F G reg
  let t := quadricsSecondSection F G
  let g := degreeSection (polyGrading k 5) 2 G
  have ht : t.eval (op ⊤) = pullbackGlobalSections i T g := Stacks.SheafOfModules.sectionsOfTop_eval_top L _
  have eqD : zeroScheme Q.subscheme L (t.eval (op ⊤)) = D :=
    (congrArg (zeroScheme Q.subscheme L) ht).trans (Stacks.Divisors.zeroScheme_pullback i T g)
  exact Scheme.Modules.isAmple_of_iso
    (invertibleSheafIsoZeroSchemeOfIsRegularSection L t (quadrics_second_regular F G reg) ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf eqD))
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i T (quadrics_twistTwo_ample k))

/-- All invertible classes on an arbitrary quadric fourfold extend to polynomial five-space. -/
theorem quadrics_first_picard_surjective {k : Type u} [Field k] (F : polyGrading k 5 2)
    (hF : F.val ≠ 0) : Function.Surjective (schemePullbackClass (quadricIdeal k F).subschemeι) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let p := projToSpecCoeff k 5
  let Q := quadricIdeal k F
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 5
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 5
  letI : IsVariety k p := IsVariety.mk
  letI : IsProperVariety k p := IsProperVariety.mk
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace P := (quasiCompact_iff_compactSpace p).1 inferInstance
  letI : IsNoetherian P := ⟨⟩
  letI hQ : Stacks.Divisors.IsEffectiveCartierDivisor Q := quadrics_first_cartier F hF
  obtain ⟨hS, hdim, fact⟩ := quadrics_five_serre_factorial k
  have van : PicardIntermediateVanishing P := by
    intro L hL q q₁ q₃
    obtain ⟨n, ⟨e⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf_general k 5 L hL
    exact (isZero_rightDerived_sections_twistingSheaf k 5 q n (isZero_twistCohomology k 5 n q (by omega))).of_iso
      (((Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q).mapIso e)
  have hs : Function.Surjective (schemePullbackClass (Q ^ (0+1)).subschemeι) := by
    intro c
    obtain ⟨M, hM, h₀⟩ := quadrics_picard_lift_tower van Q hQ c
    exact exists_ambient_picardClass_of_idealPowerStageModules p Q (quadrics_first_divisor_ample F hF)
      (hS 3) (by rw [hdim]; norm_num) fact c M hM h₀
  exact (congrArg (fun I : P.IdealSheafData => Function.Surjective (schemePullbackClass I.subschemeι))
    (pow_one Q)).mp hs

/-- All invertible sheaves on the first quadric inherit intermediate vanishing
from the hypersurface sequence, including when the quadric is singular. -/
theorem quadrics_first_picard_vanishing {k : Type u} [Field k] (F : polyGrading k 5 2)
    (hF : F.val ≠ 0) : PicardIntermediateVanishing (quadricIdeal k F).subscheme := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let Q := quadricIdeal k F
  let i := Q.subschemeι
  intro L hL q q₁ q₃
  obtain ⟨c,hc⟩ := quadrics_first_picard_surjective F hF (Q.subscheme.picardClass L hL)
  obtain ⟨M,hM,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq P.presheaf P.ringCatIsSheaf c
  obtain ⟨n,⟨e⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf_general k 5 M hM
  let hpb := Stacks.RingedSpace.modulePullback_isInvertible_of i.toLRSHom.toShHom M hM
  have eq := (pullbackClass_classOf i.toLRSHom.toShHom M hM).symm.trans hc
  obtain ⟨f⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hpb hL).1 eq
  let iso : L ≅ quadricsTwist i n := f.symm ≪≫ (Scheme.Modules.pullback i).mapIso e
  have hz := quadrics_first_twist_vanishes F hF n q (Or.inr ⟨by omega, q₃⟩)
  have subs := ModuleCat.subsingleton_of_isZero hz
  have hv : IsZero (((Stacks.Cohomology.sectionsFunctor Q.subscheme ⊤).rightDerived q).obj
      (quadricsTwist i n)) := @ModuleCat.isZero_of_subsingleton _ _ _ subs
  exact hv.of_iso (((Stacks.Cohomology.sectionsFunctor Q.subscheme ⊤).rightDerived q).mapIso iso)

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

private theorem artinian_of_finite_over_field {k : Type u} [Field k] {T : Scheme.{u}}
    (f : T ⟶ Spec (.of k)) [IsFinite f] : IsLocallyArtinian T := by
  letI : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  letI : LocallyQuasiFinite f := inferInstance
  exact IsLocallyArtinian.of_locallyQuasiFinite f

/-- A closed subset of a proper scheme over a field contained in an affine open
is a finite set of ordinary closed points. -/
theorem quadrics_finite_closed_of_affine {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [IsProper q] (Z : Closeds Y) (V : Y.Opens)
    (hV : IsAffineOpen V) (le : (Z : Set Y) ⊆ V) :
    (Z : Set Y).Finite ∧ ∀ x ∈ (Z : Set Y), IsClosed ({x} : Set Y) := by
  let I : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  let i := I.subschemeι
  have range : Set.range i = (Z : Set Y) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have whole : i ⁻¹ᵁ V = ⊤ := top_le_iff.mp fun y _ => le (range ▸ Set.mem_range_self y)
  have aff : IsAffineOpen (i ⁻¹ᵁ V) := hV.preimage i
  rw [whole] at aff
  letI : IsAffine (⊤ : I.subscheme.Opens).toScheme := aff
  letI : IsAffine I.subscheme := IsAffine.of_isIso I.subscheme.topIso.inv
  letI : IsFinite (i ≫ q) :=
    (IsFinite.iff_isProper_and_isAffineHom (f := i ≫ q)).2 ⟨inferInstance, inferInstance⟩
  letI : IsLocallyArtinian I.subscheme := artinian_of_finite_over_field (i ≫ q)
  letI : DiscreteTopology I.subscheme := IsLocallyArtinian.discreteTopology
  letI : CompactSpace I.subscheme := (quasiCompact_iff_compactSpace (i ≫ q)).1 inferInstance
  letI : Finite I.subscheme := finite_of_compact_of_discrete
  refine ⟨range ▸ Set.finite_range i, ?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := range.symm ▸ hx
  simpa only [Set.image_singleton] using i.isClosedEmbedding.isClosedMap ({y} : Set I.subscheme) isClosed_singleton

/-- Every open neighbourhood of the intersection in the first quadric misses only
finitely many closed points, since the complement is proper and contained in the
affine nonvanishing open of the restricted second quadratic equation. -/
theorem quadrics_second_neighbourhood_complement {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (U : (quadricIdeal k F).subscheme.Opens)
    (hU : (((quadricIdeal k G).comap (quadricIdeal k F).subschemeι).support :
      Set (quadricIdeal k F).subscheme) ⊆ (U : Set (quadricIdeal k F).subscheme)) :
    ((U : Set (quadricIdeal k F).subscheme)ᶜ).Finite ∧
      ∀ x ∉ U, IsClosed ({x} : Set (quadricIdeal k F).subscheme) := by
  let Q := quadricIdeal k F
  let i := Q.subschemeι
  let p := projToSpecCoeff k 5
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let T : P.Modules := twistingSheaf (polyGrading k 5) 2
  let L := quadricsTwist i 2
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 5
  letI : IsProper (i ≫ p) := inferInstance
  letI : Stacks.Ample.IsInvertibleModule P T := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) 2
  letI : Stacks.Ample.IsInvertibleModule Q.subscheme L := isInvertible_pullbackObj i T
  let t := pullbackGlobalSections i T (degreeSection (polyGrading k 5) 2 G)
  let V := Stacks.NonvanishingOpen.nonvanishingOpen Q.subscheme L t
  let Z : Closeds Q.subscheme := ⟨(U : Set Q.subscheme)ᶜ, U.isOpen.isClosed_compl⟩
  have ample := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i T (quadrics_twistTwo_ample k)
  have hV : IsAffineOpen V :=
    Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple L
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Q.subscheme L).1 ample)
      (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ (i ≫ p)) t
  have eqD : zeroScheme Q.subscheme L t = (quadricIdeal k G).comap i :=
    Stacks.Divisors.zeroScheme_pullback i T (degreeSection (polyGrading k 5) 2 G)
  refine quadrics_finite_closed_of_affine (i ≫ p) Z V hV ?_
  intro x hx
  apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L t x).2
  intro hz
  apply hx
  apply hU
  rw [← eqD]
  exact Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp hz

end FanoThreefolds

end
