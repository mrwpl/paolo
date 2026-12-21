import DelPezzo.CastelnuovoAnticanonicalSectionRank
import DelPezzo.CastelnuovoCubicMember
import DelPezzo.CastelnuovoDegreeOneMember
import DelPezzo.CastelnuovoSectionKernel

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.GenusOne (gradingK gradingKEquivSections finrank_gradingK)
open MMP.Mori (Divisor)
open Stacks.Ample (IsInvertibleModule)
open Stacks.TensorPowers (natTensorPow)
open Stacks.AlgebraicGeometry.ProjChartRatioPullback (pullbackNatTensorPowIso pullSection pullbackSectionHom_top)
open Stacks.AlgebraicGeometry.GeneratingSectionsRestrict (pullbackGlobalSections_eq_pullbackGlobalSection)

universe u

namespace DelPezzo

noncomputable section

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

private theorem surjective_restriction_of_iso {X Y : Scheme.{u}} (i : Y ⟶ X) {L N : X.Modules}
    (e : L ≅ N) (h : Function.Surjective (pullbackSectionTop i L)) :
    Function.Surjective (pullbackSectionTop i N) := by
  let q := (Scheme.Modules.pullback i).mapIso e
  intro t
  obtain ⟨a, ha⟩ := h (q.inv.app ⊤ t)
  refine ⟨e.hom.app ⊤ a, (pullbackSectionTop_naturality i e.hom a).symm.trans ?_⟩
  rw [ha]
  exact Scheme.Modules.hom_app_inv_app q _ _

private theorem surjective_restriction_unit_of_constant_target {k : Type u} [Field k]
    [IsAlgClosed k] {X Y : Scheme.{u}} (i : Y ⟶ X) (f : X ⟶ Spec (.of k))
    [IsIntegral Y] [IsProper (i ≫ f)] : Function.Surjective (pullbackSectionTop i (Scheme.unitModule X)) := by
  let q := Scheme.Modules.pullbackUnitIso i
  let c := (Scheme.ΓSpecIso (.of k)).inv
  letI : IsIso (c ≫ (i ≫ f).appTop) := structureSheaf_global_constants (i ≫ f)
  intro t
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (c ≫ (i ≫ f).appTop)).2 (q.hom.app ⊤ t)
  refine ⟨(c ≫ f.appTop) a, Scheme.Modules.hom_app_injective q _ ?_⟩
  refine (pullbackUnitIso_pullbackSectionTop i ((c ≫ f.appTop) a)).trans ?_
  change i.appTop (f.appTop (c a)) = q.hom.app ⊤ t
  exact ha

/-- The section ranks and restriction homomorphism of an actual positive-square
anticanonical member, in every degree. -/
structure AnticanonicalPrimeRestriction {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (i : Y ⟶ X) (hi : i ≫ (X ↘ Spec (.of k)) = Y ↘ Spec (.of k))
    (L : X.Modules) [IsInvertibleModule X L] (M : Y.Modules) [IsInvertibleModule Y M]
    (e : (Scheme.Modules.pullback i).obj L ≅ M) (d : ℕ) : Prop where
  surjective (n : ℕ) : Function.Surjective (GradedRestriction.onGrade i hi L M e n)
  finiteSurface (n : ℕ) : Module.Finite k (gradingK L k n)
  surfaceRank (n : ℕ) : 2 * (Module.finrank k (gradingK L k n) : ℤ) =
    (n : ℤ) * ((n : ℤ) + 1) * (d : ℤ) + 2
  zeroSurface : Module.finrank k (gradingK L k 0) = 1
  zeroCurve : Module.finrank k (gradingK M k 0) = 1
  positiveCurve (n : ℕ) : Module.finrank k (gradingK M k (n+1)) = d * (n+1)
  rankStep (n : ℕ) : Module.finrank k (gradingK L k (n+1)) =
    Module.finrank k (gradingK L k n) + Module.finrank k (gradingK M k (n+1))
  restriction : Nonempty (WeightedSextic.HyperplaneRestriction (gradingK L k) (gradingK M k))

private theorem surjective_gradedRestriction {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (i : Y ⟶ X) (hi : i ≫ (X ↘ Spec (.of k)) = Y ↘ Spec (.of k))
    (L : X.Modules) [IsInvertibleModule X L] (M : Y.Modules) [IsInvertibleModule Y M]
    (e : (Scheme.Modules.pullback i).obj L ≅ M) (n : ℕ)
    (h : Function.Surjective (pullbackSectionTop i (natTensorPow L n))) :
    Function.Surjective (GradedRestriction.onGrade i hi L M e n) := by
  let q := (pullbackNatTensorPowIso i L n).symm ≪≫ Stacks.AmplePullbackPart1.natTensorPowCongr e n
  have hs : Function.Surjective (GradedRestriction.onSections i hi L M e n) := by
    intro y
    obtain ⟨x, hx⟩ := h (q.inv.app ⊤ y)
    refine ⟨x, ?_⟩
    simp only [GradedRestriction.onSections, LinearMap.coe_mk, AddHom.coe_mk, pullSection,
      pullbackSectionHom_top, ← pullbackGlobalSections_eq_pullbackGlobalSection,
      pullbackGlobalSections_eq_pullbackSectionTop, hx]
    exact Scheme.Modules.hom_app_inv_app q _ _
  exact (gradingKEquivSections M k n).symm.surjective.comp (hs.comp (gradingKEquivSections L k n).surjective)

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- On the residual positive-square branch, an effective anticanonical member
is an integral prime divisor with multiplicity one. -/
theorem exists_anticanonicalPrime_of_no_rationalPrime (hm : A.IsMinimal) (K : Divisor A.X)
    (hK : A.IsCanonical K) (hd : 0 < A.divisorPair K K)
    (hn : ¬ A.HasCanonicalNegativeSmoothRationalPrime K) :
    ∃ R : MMP.Mori.PrimeDivisor A.X, Divisor.LinearlyEquivalent (Finsupp.single R 1 : Divisor A.X) (-K) := by
  obtain ⟨Z, hZ, hl⟩ := A.exists_effective_anticanonical_of_canonicalSquare_pos K hK hd
  have hs : ∃ R : MMP.Mori.PrimeDivisor A.X, Z = Finsupp.single R 1 := by
    by_contra h
    exact hn (A.rationalPrime_of_anticanonical_member_not_prime hm K hK hd Z hZ hl
      (fun R he => h ⟨R, he⟩))
  obtain ⟨R, rfl⟩ := hs
  exact ⟨R, hl⟩

/-- The genuine restriction of the anticanonical section algebra to an integral
prime member, with any specified identification of the restricted line bundle.
This applies uniformly in every positive canonical square, including one and two. -/
theorem anticanonicalPrime_gradedRestriction (K : Divisor A.X) (hK : A.IsCanonical K)
    (hamp : HasAmpleAnticanonicalDivisor A.s) {d : ℕ} (hpos : 0 < d)
    (hd : A.divisorPair K K = (d : ℤ)) (R : MMP.Mori.PrimeDivisor A.X)
    (hR : Divisor.LinearlyEquivalent (Finsupp.single R 1 : Divisor A.X) (-K)) :
    let H : Divisor A.X := Finsupp.single R 1
    let L := H.divisorialSheaf
    let Y := R.idealSheaf.subscheme
    let j := R.idealSheaf.subschemeι
    letI : A.X.Over (Spec (.of k)) := ⟨A.s⟩
    letI : Y.Over (Spec (.of k)) := ⟨j ≫ A.s⟩
    letI : IsInvertibleModule A.X L := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
      ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) H).isInvertibleModule_divisorialSheaf
    ∀ (M : Y.Modules) [IsInvertibleModule Y M] (e : (Scheme.Modules.pullback j).obj L ≅ M),
      AnticanonicalPrimeRestriction (k := k) j rfl L M e d := by
  let H : Divisor A.X := Finsupp.single R 1
  let L := H.divisorialSheaf
  let Y := R.idealSheaf.subscheme
  let j := R.idealSheaf.subschemeι
  let p := j ≫ A.s
  letI : A.X.Over (Spec (.of k)) := ⟨A.s⟩
  letI : Y.Over (Spec (.of k)) := ⟨p⟩
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI : IsInvertibleModule A.X L := (cart H).isInvertibleModule_divisorialSheaf
  letI : IsInvertibleModule A.X (-K).divisorialSheaf := (cart (-K)).isInvertibleModule_divisorialSheaf
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  have hY := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two A.surface.1.toIsVariety A.surface.2.2 R
  letI : IsIntegral Y := hY.1
  letI : IsCurve k p := (isCurve_iff k p).mpr ⟨{}, hY.2⟩
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) := structureSheaf_global_constants p
  change ∀ (M : Y.Modules) [IsInvertibleModule Y M] (e : (Scheme.Modules.pullback j).obj L ≅ M),
    AnticanonicalPrimeRestriction (k := k) j rfl L M e d
  intro M _ e
  obtain ⟨hg, hdeg⟩ := A.anticanonicalPrime_genus_and_degree K hK R hR
  have hm : invertibleCurveDegree k p hY.2.le M = d :=
    (invertibleCurveDegree_eq_of_iso k p hY.2.le e).symm.trans (hdeg.trans hd)
  have onto (n : ℕ) : Function.Surjective (GradedRestriction.onGrade (k := k) j rfl L M e n) := by
    apply surjective_gradedRestriction
    cases n with
    | zero =>
      let z := Stacks.AmplePullbackPart1.natTensorPowIsoTensorPowModule A.X L 0 ≪≫
        Stacks.Ample.tensorPowModuleZeroIso A.X L
      exact surjective_restriction_of_iso j z.symm (surjective_restriction_unit_of_constant_target j A.s)
    | succ n =>
      obtain ⟨v⟩ := MMP.LcBpf.nonempty_tensorPowModule_iso_divisorialSheaf H (cart H) (n+1)
      let z := Stacks.AmplePullbackPart1.natTensorPowIsoTensorPowModule A.X L (n+1) ≪≫ v ≪≫
        eqToIso (congrArg Divisor.divisorialSheaf (succ_nsmul H n))
      apply surjective_restriction_of_iso j z.symm
      have hs := (A.anticanonicalPrime_section_sequence K hK hamp R hR n).1
      intro y
      obtain ⟨x, hx⟩ := hs y
      exact ⟨x, (pullbackGlobalSections_eq_pullbackSectionTop j _ x).symm.trans hx⟩
  have sizeX (n : ℕ) : 2 * (Module.finrank k (gradingK L k n) : ℤ) =
      (n : ℤ) * ((n : ℤ)+1) * d + 2 := by
    obtain ⟨v⟩ := MMP.LcBpf.nonempty_tensorPowModule_iso_divisorialSheaf (-K) (cart (-K)) n
    let z := Stacks.AmplePullbackPart1.natTensorPowCongr hR.divisorialSheafIso n ≪≫
      Stacks.AmplePullbackPart1.natTensorPowIsoTensorPowModule A.X (-K).divisorialSheaf n ≪≫ v
    have he := (cohomologyOverFieldZeroLinearEquivGlobalSectionsOver A.s (natTensorPow L n)).finrank_eq.trans
      (((globalSectionsOver A.s).mapIso z).toLinearEquiv.finrank_eq)
    change Module.finrank k (cohomologyOverField k A.s (natTensorPow L n) 0) =
      Module.finrank k (A.divisorSections (n • (-K))) at he
    have hr := (finrank_gradingK L k n).trans he
    exact (congrArg (fun x : ℕ => 2 * (x : ℤ)) hr).trans
      ((A.twice_rank_anticanonical_multiple K hK hamp n).trans
        (congrArg (fun x : ℤ => (n : ℤ) * ((n : ℤ)+1) * x + 2) hd))
  have finite (n : ℕ) : Module.Finite k (gradingK L k n) := by
    letI : Module.Free k (gradingK L k n) := Module.Free.of_divisionRing k (gradingK L k n)
    apply Module.finite_of_finrank_pos
    have h := sizeX n
    have hn : 0 ≤ (n : ℤ) * ((n : ℤ) + 1) * (d : ℤ) := by positivity
    omega
  have zeroX : Module.finrank k (gradingK L k 0) = 1 := by
    have h := sizeX 0
    simp only [Nat.cast_zero, zero_mul, zero_add] at h
    omega
  have zeroY : Module.finrank k (gradingK M k 0) = 1 := by
    let z := Stacks.AmplePullbackPart1.natTensorPowIsoTensorPowModule Y M 0 ≪≫ Stacks.Ample.tensorPowModuleZeroIso Y M
    obtain ⟨c⟩ := structureSheaf_cohomology_zero_equiv p
    exact (finrank_gradingK M k 0).trans ((finrank_cohomologyOverField_eq_of_iso k p z 0).trans
      (c.finrank_eq.trans (Module.finrank_self k)))
  have sizeY (n : ℕ) : Module.finrank k (gradingK M k (n+1)) = d * (n+1) := by
    let T := natTensorPow M (n+1)
    letI : IsInvertibleModule Y T := Stacks.SectionProduct.isInvertibleModule_natTensorPow M (n+1)
    letI : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property T :=
      Stacks.SectionProduct.isInvertibleModule_natTensorPow M (n+1)
    let z := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso Y M ((n+1 : ℕ) : ℤ) ≪≫
      (Stacks.AmplePullbackPart1.natTensorPowIsoTensorPowModule Y M (n+1)).symm
    have ht : invertibleCurveDegree k p hY.2.le T = (d : ℤ) * (n+1) := by
      rw [← invertibleCurveDegree_eq_of_iso k p hY.2.le z, invertibleCurveDegree_tensorPower_eq_mul_of_isCurve, hm]
      push_cast
      ring
    letI := ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_one_of_two_mul_genus_sub_one_le_invertibleCurveDegree
      k p T inferInstance (by
        rw [show genus p = 1 from hg, ht]
        have hp : 0 < (d : ℤ) * (n+1) := mul_pos (by exact_mod_cast hpos) (by omega)
        omega))
    have rr := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k p hY.2.le T
    have h1zero : Module.finrank k (cohomologyOverField k p T 1) = 0 := Module.finrank_zero_of_subsingleton
    rw [h1zero, Nat.cast_zero, sub_zero, ht, show genus p = 1 from hg] at rr
    rw [finrank_gradingK]
    exact_mod_cast (show (Module.finrank k (cohomologyOverField k p T 0) : ℤ) = d * (n+1) by omega)
  have step (n : ℕ) : Module.finrank k (gradingK L k (n+1)) =
      Module.finrank k (gradingK L k n) + Module.finrank k (gradingK M k (n+1)) := by
    rw [sizeY]
    have h := sizeX (n+1)
    push_cast at h
    exact_mod_cast (show (Module.finrank k (gradingK L k (n+1)) : ℤ) =
      Module.finrank k (gradingK L k n) + (d : ℤ)*((n : ℤ)+1) by
        have h' : 2 * (Module.finrank k (gradingK L k (n+1)) : ℤ) =
            2 * (Module.finrank k (gradingK L k n) + (d : ℤ)*((n : ℤ)+1)) := by
          linear_combination h - sizeX n
        omega)
  exact ⟨onto, finite, sizeX, zeroX, zeroY, sizeY, step,
    GradedRestriction.exists_hyperplaneRestriction (k := k) j rfl L M e finite onto zeroX zeroY step⟩

/-- The residual surface of canonical square one supplies a genuine integral genus-one
prime and an ample surface line bundle. Its restriction is the actual degree-one
polarization giving both the genus-one section algebra and the graded hyperplane sequence. -/
theorem degreeOne_anticanonical_sectionGeometry (hm : A.IsMinimal) (K : Divisor A.X)
    (hK : A.IsCanonical K) (hd : A.divisorPair K K = 1)
    (hamp : HasAmpleAnticanonicalDivisor A.s) (hn : ¬ A.HasCanonicalNegativeSmoothRationalPrime K) :
    letI : A.X.Over (Spec (.of k)) := ⟨A.s⟩
    ∃ R : MMP.Mori.PrimeDivisor A.X, Divisor.LinearlyEquivalent (Finsupp.single R 1 : Divisor A.X) (-K) ∧
      let H : Divisor A.X := Finsupp.single R 1
      let L := H.divisorialSheaf
      let Y := R.idealSheaf.subscheme
      let j := R.idealSheaf.subschemeι
      letI : Y.Over (Spec (.of k)) := ⟨j ≫ A.s⟩
      letI : IsInvertibleModule A.X L := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
        ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) H).isInvertibleModule_divisorialSheaf
      IsIntegral Y ∧ genus (j ≫ A.s) = 1 ∧ Stacks.Ample.IsAmple A.X L ∧
        ∃ (M : Y.Modules) (hM : IsInvertibleModule Y M), letI := hM
          ∃ e : (Scheme.Modules.pullback j).obj L ≅ M, Nonempty (Stacks.GenusOneSectionRing.Data (gradingK M k) 1) ∧
            AnticanonicalPrimeRestriction (k := k) j rfl L M e 1 := by
  letI : A.X.Over (Spec (.of k)) := ⟨A.s⟩
  obtain ⟨R, hR⟩ := A.exists_anticanonicalPrime_of_no_rationalPrime hm K hK (by omega) hn
  let H : Divisor A.X := Finsupp.single R 1
  let L := H.divisorialSheaf
  let Y := R.idealSheaf.subscheme
  let j := R.idealSheaf.subschemeι
  let p := j ≫ A.s
  letI : Y.Over (Spec (.of k)) := ⟨p⟩
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI : IsInvertibleModule A.X L := (cart H).isInvertibleModule_divisorialSheaf
  letI : IsInvertibleModule A.X (-K).divisorialSheaf := (cart (-K)).isInvertibleModule_divisorialSheaf
  have hY := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two A.surface.1.toIsVariety A.surface.2.2 R
  letI : IsIntegral Y := hY.1
  letI : IsCurve k p := (isCurve_iff k p).mpr ⟨{}, hY.2⟩
  letI : IsCurve k (Y ↘ Spec (.of k)) := inferInstanceAs (IsCurve k p)
  letI : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  letI : IsInvertibleModule Y ((Scheme.Modules.pullback j).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback j L
  obtain ⟨hg, hdeg⟩ := A.anticanonicalPrime_genus_and_degree K hK R hR
  obtain ⟨K₀, h₀, c₀, a₀⟩ := hamp
  have hA := (canonical_representative_ample_iff A.s sm h₀ hK c₀ (cart (-K))).1 a₀
  have ha : Stacks.Ample.IsAmple A.X L := (stacks_isAmple_iff_of_iso hR.divisorialSheafIso).2 hA
  obtain ⟨M, hM, ⟨e⟩, dM⟩ := exists_degreeOne_sectionRingData (X := Y) (k := k) hg
    ((Scheme.Modules.pullback j).obj L) (hdeg.trans hd)
  letI := hM
  exact ⟨R, hR, hY.1, hg, ha, M, hM, e, dM,
    A.anticanonicalPrime_gradedRestriction K hK ⟨K₀, h₀, c₀, a₀⟩ (d := 1) (by decide) hd R hR M e⟩

end CastelnuovoSurface

end

end DelPezzo
