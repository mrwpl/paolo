import DelPezzo.CastelnuovoDegreeOneGeometry
import DelPezzo.CastelnuovoQuarticPresentation
import DelPezzo.CastelnuovoQuarticMarking
import DelPezzo.CastelnuovoSexticQuotient
import DelPezzo.CastelnuovoSectionModelEuler
import DelPezzo.CastelnuovoPrimitiveSquare
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.GlobalGenerationLargeDegree

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open AlgebraicGeometry.GenusOne (gradingK)
open Stacks.Ample (IsInvertibleModule)
open Stacks.GradedSections (sectionRing)
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- A minimal Castelnuovo surface of canonical square two carries a canonical-negative
smooth rational prime of nonnegative square over its ground field. The residual
anticanonical model is the actual quartic double plane, obtained from its section algebra. -/
theorem hasCanonicalNegativeSmoothRationalPrime_of_square_eq_two (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hd : A.divisorPair K K = 2) :
    A.HasCanonicalNegativeSmoothRationalPrime K := by
  classical
  by_contra hn
  obtain h | ⟨_,hamp,_,_⟩ := A.smoothRationalPrime_or_canonical_generates hm K hK
  · exact hn h
  letI : A.X.Over (Spec (.of k)) := ⟨A.s⟩
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : IsProper (A.X ↘ Spec (.of k)) := inferInstanceAs (IsProper A.s)
  letI : Smooth (A.X ↘ Spec (.of k)) := inferInstanceAs (Smooth A.s)
  obtain ⟨R,hR⟩ := A.exists_anticanonicalPrime_of_no_rationalPrime hm K hK (by omega) hn
  let H : Divisor A.X := Finsupp.single R 1
  let L := H.divisorialSheaf
  let Y := R.idealSheaf.subscheme
  let j := R.idealSheaf.subschemeι
  let p := j ≫ A.s
  let M := (Scheme.Modules.pullback j).obj L
  letI : Y.Over (Spec (.of k)) := ⟨p⟩
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI : IsInvertibleModule A.X L := (cart H).isInvertibleModule_divisorialSheaf
  letI : IsInvertibleModule A.X (-K).divisorialSheaf := (cart (-K)).isInvertibleModule_divisorialSheaf
  letI : IsInvertibleModule Y M := AlgebraicGeometry.isInvertible_pullbackObj j L
  have hY := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two A.surface.1.toIsVariety A.surface.2.2 R
  letI : IsIntegral Y := hY.1
  letI : IsCurve k p := (isCurve_iff k p).mpr ⟨{},hY.2⟩
  letI : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) := structureSheaf_global_constants p
  let S : CohenMacaulayCurveSituation.{u} := { k := k, X := Y, f := p, dimension_one := hY.2 }
  obtain ⟨hg, hr⟩ := A.anticanonicalPrime_genus_and_degree K hK R hR
  have hdeg : invertibleCurveDegree k p hY.2.le M = 2 := hr.trans hd
  have hgen := S.isGeneratedByGlobalSections_of_two_mul_genus_le M (by
    change 2 * (genus p : ℤ) ≤ invertibleCurveDegree k p _ M
    rw [hg,hdeg]; decide)
  have hh := isZero_cohomologyOverField_one_of_two_mul_genus_sub_one_le_invertibleCurveDegree k p M
    inferInstance (by rw [hg,hdeg]; decide)
  have hconst : Function.Surjective
      (Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.baseRingHom k Y) :=
    (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop)).2
  let D := A.anticanonicalPrime_gradedRestriction K hK hamp (d := 2) (by decide) hd R hR M (Iso.refl _)
  obtain ⟨b,y,hb,hy,hN⟩ := WeightedQuartic.curve_section_normal_forms hY.2.le M hgen hh hconst
    (by simpa using D.positiveCurve 0) (by simpa using D.positiveCurve 1)
  obtain ⟨v,z,hv,hz,hvN⟩ := WeightedQuartic.lift_member_normal_forms (gradingK L k) (gradingK M k)
    D.restriction.some b y hb hy hN
  obtain ⟨w,F,hw,heq,hforms⟩ := WeightedQuartic.exists_short_quartic_presentation (gradingK L k) v z hv hz hvN
  let W := LowDegreeIncidence.Quartic.doubleCover F
  let vs : Fin 4 → sectionRing L := Fin.snoc v w
  have first : (fun i : Fin 3 => vs i.castSucc) = v := funext fun i => by simp [vs]
  have last : vs 3 = w :=
    Fin.snoc_last (n := 3) (α := fun _ : Fin 4 => sectionRing L) (x := w) (p := v)
  have homogeneous (i : Fin 4) : vs i ∈ gradingK L k (![1,1,1,2] i) := by
    fin_cases i
    · exact (congrFun first 0).symm ▸ hv 0
    · exact (congrFun first 1).symm ▸ hv 1
    · exact (congrFun first 2).symm ▸ hv 2
    · exact last.symm ▸ hw
  have unq := WeightedQuartic.quartic_normal_form_unique (gradingK L k) hv hw hforms
    D.finiteSurface D.surfaceRank
  obtain ⟨e,hf,hi⟩ := DelPezzo.exists_graded_equiv_of_monic_last (gradingK L k) ![1,1,1,2] W.ideal F.1
    rfl vs homogeneous (by rw [first,last]; exact heq)
    (WeightedQuartic.quartic_eval_surjective (gradingK L k) v w hforms) (by rw [first,last]; exact unq)
  obtain ⟨K₀,h₀,c₀,a₀⟩ := hamp
  have hA := (canonical_representative_ample_iff A.s sm h₀ hK c₀ (cart (-K))).1 a₀
  have ha : Stacks.Ample.IsAmple A.X L := (stacks_isAmple_iff_of_iso hR.divisorialSheafIso).2 hA
  have hEuler := hasEulerLineBundle_of_ample_section_presentation A.surface.2.2 L ha W.grading e hf hi
    (by
      dsimp only
      intro hs hu dimW
      letI : Smooth W.toSpec := hs
      letI : IsIntegral W.model := hu
      exact LowDegreeIncidence.Quartic.hasEulerLineBundle_of_smooth_doubleCover F dimW)
  obtain ⟨N,hN,hlt⟩ := hEuler
  letI := hN
  exact hn (A.exists_smoothRationalPrime_of_euler_lt_unit hm K hK N hlt)

end

end DelPezzo.CastelnuovoSurface
