import FanoThreefolds.QuadricsSuppliedFirst
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyCriterion
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import StacksFrontier.AlgebraicGeometry.Groupoids.OverField.Morphisms.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.TestModuleStalk
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularProjectiveSpace
import StacksFrontier.RingTheory.LocalCompleteIntersection.Basic
import FanoThreefolds.QuadricsSuppliedPicardComplement
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.RegularDivisorExtension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SerreCondition
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.CompleteIntersectionPicardTrivial
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.ExtensionAcrossPoint
import FanoThreefolds.QuadricsSuppliedNumerics
import FanoThreefolds.CubicNumericalPicard

section

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

/-- Every closed stalk of a nonzero quadric in polynomial five-space is a
four-dimensional complete intersection. This applies to singular quadric points. -/
theorem quadrics_first_closed_stalk (k : Type u) [Field k] (F : polyGrading k 5 2)
    (hF : F.val ≠ 0) (x : (quadricIdeal k F).subscheme)
    (closed : IsClosed ({x} : Set (quadricIdeal k F).subscheme)) :
    letI := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 5)
    letI := isLocallyNoetherian_of_isClosedImmersion (quadricIdeal k F).subschemeι
    LocalCompleteIntersection.IsCompleteIntersectionRing ((quadricIdeal k F).subscheme.presheaf.stalk x) ∧
      ringKrullDim ((quadricIdeal k F).subscheme.presheaf.stalk x) = 4 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let Q := quadricIdeal k F
  let i := Q.subschemeι
  let q := i ≫ projToSpecCoeff k 5
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 5)
  letI : IsLocallyNoetherian Q.subscheme := isLocallyNoetherian_of_isClosedImmersion i
  let R := P.presheaf.stalk (i x)
  let A := Q.subscheme.presheaf.stalk x
  let φ : R →+* A := (i.stalkMap x).hom
  letI : IsRegularLocalRing R := Stacks.AlgebraicGeometry.ProjPolyChart.isRegularLocalRing_stalk_proj k 5 (i x)
  letI : IsRegularRing R :=
    ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).mp (inferInstance : IsRegularLocalRing R)
  obtain ⟨r,regular,span⟩ := exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor
    Q (quadrics_first_cartier F hF) (i x)
  have ker : RingHom.ker φ = Ideal.span {r} :=
    (IdealSheafData.ker_stalkMap_subschemeι Q x).trans span
  have generator : Ideal.ofList [r] = RingHom.ker φ := (Ideal.ofList_singleton r).trans ker.symm
  have seq : RingTheory.Sequence.IsRegular R [r] := by
    constructor
    · exact (RingTheory.Sequence.isWeaklyRegular_singleton_iff R r).2 regular.left
    · rw [Ideal.smul_eq_mul, Ideal.mul_top, generator]
      exact (RingHom.ker_ne_top φ).symm
  let m := IsLocalRing.maximalIdeal R
  letI : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  letI : IsLocalization.AtPrime R m :=
    IsLocalization.of_le_isUnit (fun a ha => IsLocalRing.notMem_maximalIdeal.mp ha)
  have sub : RingHom.ker φ ≤ m := IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)
  have map : RingHom.ker φ = (RingHom.ker φ).map (algebraMap R R) := by simp
  have witness : ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧
      Ideal.ofList rs = (RingHom.ker φ).map (algebraMap R R) :=
    ⟨[r], seq, generator.trans map⟩
  have criterion :
      LocalCompleteIntersection.IsCompleteIntersectionCompleteLocalRing
        (AdicCompletion (IsLocalRing.maximalIdeal A) A) ↔
        ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧
          Ideal.ofList rs = (RingHom.ker φ).map (algebraMap R R) :=
    (LocalCompleteIntersection.quotient_regular_ring_tfae m (RingHom.ker φ)
      sub R A φ (i.stalkMap_surjective x) map).out 1 2
  have ci := criterion.mpr witness
  refine ⟨ci.2, ?_⟩
  have rel : RelativeDimension q 4 := quadrics_first_relativeDimension F hF
  exact (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point q x closed).symm.trans
    ((topologicalKrullDimAt_eq_fiber_of_subsingleton q x).trans
      ((relativeDimension_iff_forall_topologicalKrullDimAt q 4).mp rel x))

end FanoThreefolds

end

section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

theorem quadrics_first_serre {k : Type u} [Field k] (F : polyGrading k 5 2)
    (hF : F.val ≠ 0) (n : ℕ) :
    letI := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 5)
    letI := isLocallyNoetherian_of_isClosedImmersion (quadricIdeal k F).subschemeι
    HasPropertySk (quadricIdeal k F).subscheme n := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 5)
  exact isEffectiveCartierDivisor_hasPropertySk (quadricIdeal k F)
    (quadrics_first_cartier F hF) (n+1) (by omega) ((quadrics_five_serre_factorial k).1 (n+1))

/-- The smooth base locus makes the first quadric regular along the second
cut. The complement of its regular locus consists of closed points of
codimension four. Serre's criterion and connectedness therefore give an
integral first quadric, without assuming a smooth member of the pencil. -/
theorem quadrics_first_integral_of_smooth_second {k : Type u} [Field k] [PerfectField k]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (smooth : Smooth (((quadricIdeal k G).comap (quadricIdeal k F).subschemeι).subschemeι ≫
      (quadricIdeal k F).subschemeι ≫ projToSpecCoeff k 5)) : IsIntegral (quadricIdeal k F).subscheme := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let Q := quadricIdeal k F
  let D := (quadricIdeal k G).comap Q.subschemeι
  let q := Q.subschemeι ≫ projToSpecCoeff k 5
  have hF := (quadrics_pair_cancel F G reg).1
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 5)
  letI : IsLocallyNoetherian Q.subscheme := isLocallyNoetherian_of_isClosedImmersion Q.subschemeι
  letI : LocallyOfFiniteType q :=
    @locallyOfFiniteType_comp _ _ _ _ _ (quadrics_cut_locallyOfFiniteType _) (quadrics_five_locallyOfFiniteType k)
  letI : Smooth (D.subschemeι ≫ q) := smooth
  have op : IsOpen {x : Q.subscheme | IsRegularLocalRing (Q.subscheme.presheaf.stalk x)} := by
    rw [← smoothAt_locus_eq_regular_locus k q]
    exact isOpen_smoothAt_locus q
  let U : Q.subscheme.Opens := ⟨_, op⟩
  have inc : (D.support : Set Q.subscheme) ⊆ U := by
    intro x hx
    exact isRegularLocalRing_stalk_of_isEffectiveCartierDivisor_of_stalk D (quadrics_second_cartier F G reg)
      x hx (isRegularLocalRing_stalk_of_smooth_over_field (D.subschemeι ≫ q) _)
  have cls := (quadrics_second_neighbourhood_complement F G U inc).2
  have low : IsRegularInCodimension Q.subscheme 1 := by
    intro x dim
    by_contra h
    have hx : x ∉ U := h
    have h4 := (quadrics_first_closed_stalk k F hF x (cls x hx)).2
    rw [h4] at dim
    norm_num at dim
  letI : IsNormal Q.subscheme := (isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one _).2
    ⟨quadrics_first_serre F hF 2, low⟩
  letI : ConnectedSpace Q.subscheme := quadrics_first_connected F hF
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClass_comp schemePullbackClass_id)
open Stacks.PuncturedSpectrumPicard
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

set_option maxHeartbeats 1000000 in
private theorem quadrics_picard_fill_finset {Y : Scheme.{u}} [NoetherianSpace Y] (S : Finset Y) :
    ∀ (A : Y.Opens), (A : Set Y) = (S : Set Y)ᶜ →
    (∀ x ∈ S, IsClosed ({x} : Set Y) ∧
      Subsingleton (ofScheme (Stacks.Divisors.puncturedSpectrum (Y.presheaf.stalk x)).toScheme)) →
    Function.Surjective (schemePullbackClass A.ι) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro A hA _ c
    have eqtop : A = ⊤ := by
      apply Opens.ext
      change (A : Set Y) = Set.univ
      rw [hA, Finset.coe_empty, Set.compl_empty]
    subst A
    refine ⟨schemePullbackClass Y.topIso.inv c, ?_⟩
    change schemePullbackClass Y.topIso.hom (schemePullbackClass Y.topIso.inv c) = c
    rw [schemePullbackClass_comp, Iso.hom_inv_id, schemePullbackClass_id]
  | @insert x S hx ih =>
    intro A hA localData
    have cl (y : Y) (hy : y ∈ S) := (localData y (Finset.mem_insert_of_mem hy)).1
    have scl : IsClosed (S : Set Y) := by
      rw [← Set.biUnion_of_singleton (S : Set Y)]
      exact S.finite_toSet.isClosed_biUnion cl
    let V : Y.Opens := ⟨(S : Set Y)ᶜ, scl.isOpen_compl⟩
    have prev := ih V rfl (fun y hy => localData y (Finset.mem_insert_of_mem hy))
    let v : V.toScheme := ⟨x,hx⟩
    obtain ⟨closedX, localPic⟩ := localData x (Finset.mem_insert_self _ _)
    have closedV : IsClosed ({v} : Set V.toScheme) := by
      have eq : ({v} : Set V.toScheme) = V.ι ⁻¹' ({x} : Set Y) :=
        Set.ext fun z => show z = v ↔ z.val = x from Subtype.ext_iff
      rw [eq]
      exact closedX.preimage V.ι.continuous
    let W := GlueingNearPoint.puncturedOpen closedV
    letI : NoetherianSpace V.toScheme := NoetherianSpace.set (V : Set Y)
    have punct : Function.Surjective (schemePullbackClass W.ι) := by
      apply surjective_schemePullbackClass_puncturedOpen closedV (quasiCompact_ι_of_noetherianSpace _)
      rw [preimage_puncturedOpen_fromSpecStalk closedV]
      exact subsingleton_picard_of_schemeIso
        (puncturedSpectrumIsoOfRingEquiv (V.stalkIso v).commRingCatIsoToRingEquiv.symm) localPic
    have image : V.ι ''ᵁ W = A := by
      apply Opens.ext
      change V.ι '' ({v} : Set V.toScheme)ᶜ = (A : Set Y)
      rw [hA, Finset.coe_insert]
      apply Set.ext
      intro y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact fun h => h.elim (fun e => hz (Subtype.ext e)) z.2
      · intro h
        have ys : y ∉ S := fun hy => h (Set.mem_insert_of_mem _ hy)
        exact ⟨⟨y,ys⟩,fun e => h (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val e))),rfl⟩
    let e := V.ι.isoImage W ≪≫ Y.isoOfEq image
    have eq : e.hom ≫ A.ι = W.ι ≫ V.ι := by
      rw [show e.hom = (V.ι.isoImage W).hom ≫ (Y.isoOfEq image).hom from rfl,
        Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.Hom.isoImage_hom_ι]
    intro c
    obtain ⟨b,hb⟩ := punct (schemePullbackClass e.hom c)
    obtain ⟨a,ha⟩ := prev b
    refine ⟨a, ?_⟩
    have he : e.inv ≫ (W.ι ≫ V.ι) = A.ι := by rw [← eq, e.inv_hom_id_assoc]
    rw [← he, ← schemePullbackClass_comp, ← schemePullbackClass_comp, ha, hb,
      schemePullbackClass_comp, e.inv_hom_id, schemePullbackClass_id]

/-- Fill a finite collection of closed punctures one at a time. The local
hypothesis concerns the punctured spectra of the original scheme's stalks. -/
theorem quadrics_picard_fill_punctures {Y : Scheme.{u}} [NoetherianSpace Y]
    (U : Y.Opens) (fin : ((U : Set Y)ᶜ).Finite)
    (loc : ∀ x ∉ U, IsClosed ({x} : Set Y) ∧
      Subsingleton (ofScheme (Stacks.Divisors.puncturedSpectrum (Y.presheaf.stalk x)).toScheme)) :
    Function.Surjective (schemePullbackClass U.ι) :=
  quadrics_picard_fill_finset fin.toFinset U (by rw [fin.coe_toFinset, compl_compl])
    (fun x hx => loc x (fin.mem_toFinset.1 hx))

/-- On the possibly singular first quadric, every Picard class on an open
neighbourhood of the second cut extends over its finite closed complement. -/
theorem quadrics_second_neighbourhood_picard {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (hF : F.val ≠ 0) (U : (quadricIdeal k F).subscheme.Opens)
    (hU : (((quadricIdeal k G).comap (quadricIdeal k F).subschemeι).support :
      Set (quadricIdeal k F).subscheme) ⊆ (U : Set (quadricIdeal k F).subscheme)) :
    Function.Surjective (schemePullbackClass U.ι) := by
  let Q := quadricIdeal k F
  let q := Q.subschemeι ≫ projToSpecCoeff k 5
  letI : LocallyOfFiniteType (projToSpecCoeff k 5) := quadrics_five_locallyOfFiniteType k
  letI : LocallyOfFiniteType Q.subschemeι := quadrics_cut_locallyOfFiniteType _
  letI : LocallyOfFiniteType q := locallyOfFiniteType_comp _ _
  letI : IsLocallyNoetherian Q.subscheme := LocallyOfFiniteType.isLocallyNoetherian q
  letI : CompactSpace Q.subscheme := (quasiCompact_iff_compactSpace q).1 inferInstance
  letI : IsNoetherian Q.subscheme := ⟨⟩
  obtain ⟨f,hc⟩ := quadrics_second_neighbourhood_complement F G U hU
  apply quadrics_picard_fill_punctures U f
  intro x hx
  obtain ⟨ci,dim⟩ := quadrics_first_closed_stalk k F hF x (hc x hx)
  exact ⟨hc x hx, subsingleton_picardGroup_puncturedSpectrum_of_completeIntersection _
    ci (le_of_eq dim.symm)⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClass_comp
  classOf_picardRepresentative pullbackClass_classOf)
open Stacks.Algebraization
open Stacks.PuncturedSpectrumPicard (classModule)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

set_option maxHeartbeats 1400000 in
/-- Algebraize a formal Picard lift on an ample Cartier divisor. Only
neighbourhoods of this divisor need to have extendible invertible sheaves. -/
theorem quadrics_picard_extend_algebraization
    {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) [IsProperVariety k p]
    [IsNoetherian P] (D : P.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (hamp : Scheme.Modules.IsAmple P (Stacks.Divisors.divisorSheaf D))
    (hS : letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
          HasPropertySk P 3) (hd : ((3 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim P)
    (extend : ∀ U : P.Opens, (D.support : Set P) ⊆ U → Function.Surjective (schemePullbackClass U.ι))
    (c₀ : ofScheme (D ^ (0 + 1)).subscheme) (M : Stacks.Coherent.IdealPowerStageModules D)
    (hM : ∀ n, Scheme.Modules.IsFiniteLocallyFree (M.obj n))
    (h₀ : Nonempty (M.obj 0 ≅ classModule c₀)) :
    ∃ a : ofScheme P, schemePullbackClass (D ^ (0 + 1)).subschemeι a = c₀ := by
  classical
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have free : IsFiniteLocallyFreeAdic D M.adicSystem :=
    fun n => ⟨M.obj n, hM n, ⟨eqToIso (M.adicSystem_obj n).symm⟩⟩
  obtain ⟨G, ⟨e⟩, V, hV, hG⟩ :=
    exists_completion_iso_of_hasPropertySk_three p D hamp M.adicSystem free hd hS
  have range : Set.range (D ^ (0 + 1)).subschemeι = (D.support : Set P) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ]
  letI : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  obtain ⟨j, hj, ⟨iso⟩⟩ := M.exists_pullback_iso_of_completion_iso V (range.symm ▸ hV)
    (restrictCoherentModules V.ι G)
    ((completionRestrictOpenIso V.ι D G).symm ≪≫ Functor.isoWhiskerRight e _)
  let GV := (restrictCoherentModules V.ι G).obj
  obtain ⟨W, hW, hInv⟩ :=
    Stacks.PuncturedSpectrumPicard.exists_opens_isInvertible_of_pullback_iso GV hG j c₀ (iso ≪≫ h₀.some)
  have hW' : Set.range j.base ⊆ Set.range W.ι.base := by rwa [Scheme.Opens.range_ι]
  let t := IsOpenImmersion.lift W.ι j hW'
  have ht : t ≫ W.ι = j := IsOpenImmersion.lift_fac _ _ _
  let b := W.toScheme.picardClass ((Scheme.Modules.pullback W.ι).obj GV) hInv
  have hb : schemePullbackClass t b = c₀ := by
    refine (pullbackClass_classOf t.toLRSHom.toShHom _ hInv).trans ?_
    rw [← classOf_picardRepresentative _ c₀]
    exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
      ⟨(Scheme.Modules.pullbackComp t W.ι).app GV ≪≫ (Scheme.Modules.pullbackCongr ht).app GV ≪≫ iso ≪≫ h₀.some⟩
  let U := V.ι ''ᵁ W
  let eW := V.ι.isoImage W
  have triangle : (t ≫ eW.hom) ≫ U.ι = (D ^ (0 + 1)).subschemeι := by
    rw [Category.assoc, Scheme.Hom.isoImage_hom_ι, ← Category.assoc t, ht, hj]
  have allPoints : (D.support : Set P) ⊆ U := by
    rw [← range, ← triangle]
    rintro _ ⟨x,rfl⟩
    exact ((t ≫ eW.hom) x).property
  obtain ⟨a,ha⟩ := extend U allPoints (schemePullbackClass eW.inv b)
  refine ⟨a, ?_⟩
  rw [← triangle, ← schemePullbackClass_comp, ha, schemePullbackClass_comp,
    Category.assoc, eW.hom_inv_id, Category.comp_id, hb]

/-- Every line bundle on a smooth regular intersection extends to its first
quadric, including pencils whose specified first member is singular. -/
theorem quadrics_second_picard_surjective {k : Type u} [Field k] [PerfectField k]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (smooth : Smooth (((quadricIdeal k G).comap (quadricIdeal k F).subschemeι).subschemeι ≫
      (quadricIdeal k F).subschemeι ≫ projToSpecCoeff k 5)) :
    Function.Surjective (schemePullbackClass ((quadricIdeal k G).comap (quadricIdeal k F).subschemeι).subschemeι) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let Q := quadricIdeal k F
  let D := (quadricIdeal k G).comap Q.subschemeι
  let q := Q.subschemeι ≫ projToSpecCoeff k 5
  letI : IsProper q := inferInstanceAs (IsProper (Q.subschemeι ≫ projToSpecCoeff k 5))
  letI : LocallyOfFiniteType q :=
    @locallyOfFiniteType_comp _ _ _ _ _ (quadrics_cut_locallyOfFiniteType _) (quadrics_five_locallyOfFiniteType k)
  letI : IsIntegral Q.subscheme := quadrics_first_integral_of_smooth_second F G reg smooth
  letI : IsVariety k q := ⟨⟩
  letI : IsProperVariety k q := ⟨⟩
  letI : IsLocallyNoetherian Q.subscheme := LocallyOfFiniteType.isLocallyNoetherian q
  letI : CompactSpace Q.subscheme := (quasiCompact_iff_compactSpace q).1 inferInstance
  letI : IsNoetherian Q.subscheme := ⟨⟩
  letI hD : Stacks.Divisors.IsEffectiveCartierDivisor D := quadrics_second_cartier F G reg
  have hF := (quadrics_pair_cancel F G reg).1
  have dim : topologicalKrullDim Q.subscheme = 4 :=
    topologicalKrullDim_eq_of_relativeDimension q (quadrics_first_relativeDimension F hF)
  have hs : Function.Surjective (schemePullbackClass (D ^ (0+1)).subschemeι) := by
    intro c
    obtain ⟨M, hM, h₀⟩ := quadrics_picard_lift_tower (quadrics_first_picard_vanishing F hF) D hD c
    exact quadrics_picard_extend_algebraization q D (quadrics_second_divisor_ample F G reg)
      (quadrics_first_serre F hF 3) (by rw [dim]; norm_num) (quadrics_second_neighbourhood_picard F G hF) c M hM h₀
  exact (congrArg (fun I : Q.subscheme.IdealSheafData => Function.Surjective (schemePullbackClass I.subschemeι))
    (pow_one D)).mp hs

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClass_comp schemePullbackClass_id)
open Stacks.SheafOfModules (pullbackPicardHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- Pullback along the original embedding into five-space is surjective on
Picard groups, using both actual equations and the source isomorphism over the ambient space. -/
theorem quadrics_supplied_picard_restriction {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G) (smooth : Smooth (j ≫ projToSpecCoeff k 5)) :
    Function.Surjective (pullbackPicardHom j) := by
  let Q := quadricIdeal k F
  let D := (quadricIdeal k G).comap Q.subschemeι
  let p := projToSpecCoeff k 5
  let i := D.subschemeι ≫ Q.subschemeι
  letI : Smooth (j ≫ p) := smooth
  obtain ⟨e, tr⟩ := quadrics_exists_iterated_presentation j F G ideal
  have tri : e.hom ≫ i = j := tr
  have base : e.hom ≫ (i ≫ p) = j ≫ p := by rw [← Category.assoc, tri]
  have back : e.inv ≫ (j ≫ p) = i ≫ p := by rw [← base, e.inv_hom_id_assoc]
  have sd : Smooth (D.subschemeι ≫ Q.subschemeι ≫ p) := by
    rw [← Category.assoc]
    exact back ▸ (inferInstance : Smooth (e.inv ≫ (j ≫ p)))
  intro c
  obtain ⟨b,hb⟩ := quadrics_second_picard_surjective F G reg sd (schemePullbackClass e.inv c)
  obtain ⟨a,ha⟩ := quadrics_first_picard_surjective F (quadrics_pair_cancel F G reg).1 b
  refine ⟨a, ?_⟩
  rw [← schemePullbackClass_eq_pullbackPicardHom, ← tri, ← schemePullbackClass_comp]
  change schemePullbackClass e.hom (schemePullbackClass (D.subschemeι ≫ Q.subschemeι) a) = c
  rw [← schemePullbackClass_comp, ha, hb, schemePullbackClass_comp, e.hom_inv_id, schemePullbackClass_id]

/-- The class of the actual hyperplane generates the integral Picard group
freely. Its ample degree on a proper curve identifies the numerical Picard
number with one. -/
theorem quadrics_supplied_picard {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G) (smooth : Smooth (j ≫ projToSpecCoeff k 5))
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (quadricsTwist j 1)) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass (quadricsTwist j 1) hH)) ∧
      MMP.Mori.picardNumber (j ≫ projToSpecCoeff k 5) = 1 := by
  classical
  let H := quadricsTwist j 1
  let s := j ≫ projToSpecCoeff k 5
  let h := X.picardClass H hH
  let f := (pullbackPicardHom j).comp (Stacks.PicardUFD.twistPicardHom k 5)
  have fH : f 1 = h := Stacks.SheafOfModules.pullbackPicardHom_picardClass j _
    (Stacks.PicardUFD.isInvertible_twistingSheaf k 5 1)
  have generates : Function.Surjective (zmultiplesHom X.picardGroup h) := by
    intro c
    obtain ⟨a,ha⟩ := quadrics_supplied_picard_restriction j F G reg ideal smooth c
    obtain ⟨n,rfl⟩ := Stacks.PicardUFD.twistPicardHom_surjective_general k 5 a
    refine ⟨n, ?_⟩
    change n • h = c
    rw [← fH]
    exact (DFunLike.congr_fun ((zmultiplesHom X.picardGroup).apply_symm_apply f) n).trans ha
  obtain ⟨hd,hp,invH,_,_,_,_,hAmp,_,cube,_⟩ := quadrics_supplied_polarization_cubes j F G reg ideal smooth
  letI : IsProper s := hp
  letI : Stacks.Ample.IsInvertibleModule X H := invH
  letI : IsIntegral X := (quadrics_supplied_geometry j F G reg ideal smooth).2.1
  let B := picardIntersection k s (𝟙 X) 3 hd.le
  let φ := B.toLinearMap (fun _ => h) 0
  have fixed : B (fun _ => h) = 4 :=
    (picardIntersection_picardClass k s (𝟙 X) 3 hd.le (fun _ => H)).trans cube
  have key : φ h = 4 := by
    simpa [φ, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using fixed
  have inj : Function.Injective (zmultiplesHom X.picardGroup h) := by
    intro a b hab
    change a • h = b • h at hab
    have eq : a * 4 = b * 4 := by simpa [map_zsmul, key, zsmul_eq_mul] using congrArg φ hab
    omega
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  exact ⟨⟨inj,generates⟩,picardNumber_one_of_ample_picardGenerator s H C hAmp generates⟩

end FanoThreefolds

end
