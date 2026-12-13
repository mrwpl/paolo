import FanoThreefolds.PanelBRemainingProposals
import FanoThreefolds.QuarticAuxiliaryPicard
import FanoThreefolds.SexticConstructionGeometry
import FanoThreefolds.PanelBRestartBoundCombined
import MMP.AlgebraicGeometry.Dimension.ResidueTrdeg
import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
import StacksFrontier.AlgebraicGeometry.Variety.Projective.AvoidingLines
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.IdealSheafOfHypersurface
import StacksFrontier.RingTheory.GradedAlgebra.WeightedHomogeneousPresentation
import StacksFrontier.AlgebraicGeometry.ProjTwistCompare.BaseMap
import StacksFrontier.AlgebraicGeometry.RelativeProj.Local

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelB.DegreeOne
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ordinary sextic cut out after extracting the two weighted coordinates. -/
noncomputable def ordinarySexticIdeal {k : Type u} [Field k] (G : polyGrading k 4 6) :
    (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) (6 : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 4) 6) (degreeSection (polyGrading k 4) 6 G)

theorem ordinarySextic_cartier {k : Type u} [Field k] (G : polyGrading k 4 6) (hG : G.val ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (ordinarySexticIdeal G) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) (6 : ℤ)
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := P) _ _
    (Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 4 6 G hG)

theorem ordinarySextic_divisorAmple {k : Type u} [Field k] (G : polyGrading k 4 6) (hG : G.val ≠ 0) :
    letI := ordinarySextic_cartier G hG
    Scheme.Modules.IsAmple (AlgebraicGeometry.Proj (polyGrading k 4))
      (Stacks.Divisors.divisorSheaf (ordinarySexticIdeal G)) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let A := polyGrading k 4
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  let T : ℤ → P.Modules := twistingSheaf A
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (T n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A cover n
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI := ordinarySextic_cartier G hG
  let s := degreeSection A 6 G
  let t := Stacks.PresheafOfModules.sectionOfTop (T 6).val s
  have ev : t.eval (op ⊤) = s := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have ht := isRegularSection_of_eval_top_ne_zero (X := P) (T 6) t
    (ev.trans_ne (Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 4 6 G hG))
  have eD : zeroScheme P (T 6) (t.eval (op ⊤)) = ordinarySexticIdeal G := congrArg (zeroScheme P (T 6)) ev
  obtain ⟨pow⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    A cover 6
  let pw := Stacks.Ample.tensorPowModule P (T 1) (6 : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P pw := Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) 6
  have ample := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P)
    (T 1) 6 (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4)
  exact Scheme.Modules.isAmple_of_iso
    (pow ≪≫ invertibleSheafIsoZeroSchemeOfIsRegularSection (T 6) t ht ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf eD))
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P pw).2 ample)

/-- Every class on the ordinary comparison hypersurface extends to projective four-space. -/
theorem ordinarySextic_picardSurjective {k : Type u} [Field k] (G : polyGrading k 4 6)
    (hG : G.val ≠ 0) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom (ordinarySexticIdeal G).subschemeι) := by
  letI := ordinarySextic_cartier G hG
  intro c
  obtain ⟨a, ha⟩ := projectiveFour_ampleCartier_picardSurjective (ordinarySexticIdeal G)
    (ordinarySextic_divisorAmple G hG) c
  exact ⟨a, (schemePullbackClass_eq_pullbackPicardHom _ a).symm.trans ha⟩

end
end FanoThreefolds.PanelB.DegreeOne

namespace FanoThreefolds.PanelB.DegreeOne
noncomputable section

open TopologicalSpace
open MMP.Mori (ProperCurve IsProperCurve curveSubschemeAt residueFieldDegree)
open DegreeBound (curvePicardDegree curvePicardDegree_class)
open Stacks.SheafOfModules (pullbackPicardHom)

private lemma curveClosureDim {X : Scheme.{u}} (x : X) :
    topologicalKrullDim (curveSubschemeAt x) = topologicalKrullDim (closure ({x} : Set X)) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))
  exact IsHomeomorph.topologicalKrullDim_eq _
    ((IsPreimmersion.isEmbedding I.subschemeι).toHomeomorph.trans
      (Homeomorph.setCongr (I.range_subschemeι.trans rfl))).isHomeomorph

/-- A closed point in the fibre above the generic point of a curve has finite residue
degree. Its closure therefore has the same dimension as the given curve. -/
private theorem liftCurve {k : Type u} [Field k] {Y X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (q : Y ⟶ X) [IsProper q] [Surjective q]
    (C : ProperCurve s) :
    ∃ D : ProperCurve (q ≫ s), q D.point = C.point ∧ 0 < residueFieldDegree q D.point := by
  letI : LocallyOfFiniteType q := (inferInstance : IsProper q).toLocallyOfFiniteType
  letI : LocallyOfFiniteType s := (inferInstance : IsProper s).toLocallyOfFiniteType
  letI : LocallyOfFiniteType (q ≫ s) := (inferInstance : IsProper (q ≫ s)).toLocallyOfFiniteType
  let Z := q ⁻¹' ({C.point} : Set X)
  haveI : CompactSpace Z := (q.fiberHomeo C.point).compactSpace
  obtain ⟨y, hy⟩ := q.surjective C.point
  obtain ⟨z, _, hz⟩ := IsClosed.exists_closed_singleton (X := Z) isClosed_univ ⟨⟨y,hy⟩, trivial⟩
  let v : Y := z.val
  have hv : q v = C.point := z.2
  have hclosed : IsClosed ({q.asFiber v} : Set (q.fiber (q v))) := by
    let e := (q.fiberHomeo (q v)).trans (Homeomorph.setCongr (congrArg (fun x : X => q ⁻¹' {x}) hv))
    have he : e (q.asFiber v) = z := Subtype.ext (q.fiberι_asFiber v)
    have eq : e ⁻¹' ({z} : Set Z) = {q.asFiber v} := by
      ext a
      change e a = z ↔ a = q.asFiber v
      rw [← he, e.injective.eq_iff]
    exact eq ▸ hz.preimage e.continuous
  letI := (q.residueFieldMap v).hom.toAlgebra
  letI : Module.Finite (X.residueField (q v)) (Y.residueField v) :=
    (isClosed_asFiber_iff_finite_residueField q v).1 hclosed
  letI : Algebra.IsAlgebraic (X.residueField (q v)) (Y.residueField v) :=
    Algebra.IsAlgebraic.of_finite _ _
  have htr : Stacks.Chow.residueTrdeg q v = 0 := trdeg_eq_zero
  have dim : topologicalKrullDim (closure ({v} : Set Y)) = topologicalKrullDim (closure ({C.point} : Set X)) := by
    rw [topologicalKrullDim_closure_singleton_eq_trdeg k Y (q ≫ s),
      topologicalKrullDim_closure_singleton_eq_trdeg k X s]
    change ((Cardinal.toENat (MMP.trdegΓFieldExtension k (q ≫ s) v) : ℕ∞) : WithBot ℕ∞) =
      ((Cardinal.toENat (MMP.trdegΓFieldExtension k s C.point) : ℕ∞) : WithBot ℕ∞)
    rw [MMP.trdegΓFieldExtension_comp, htr, add_zero, hv]
  refine ⟨⟨v, MMP.Mori.isProperCurve_of_isProper _ ((curveClosureDim v).trans
    (dim.trans ((curveClosureDim C.point).symm.trans C.dim_eq)))⟩, hv, ?_⟩
  exact Module.finrank_pos (R := X.residueField (q v)) (M := Y.residueField v)

/-- Pullback to a proper surjective comparison scheme detects integral Picard classes on
a smooth Fano threefold. The comparison scheme may itself be singular. -/
private theorem fanoPullbackInjective {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (amp : Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)))
    (q : Y ⟶ X) [IsProper q] [Surjective q] : Function.Injective (pullbackPicardHom q) := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  apply DegreeBound.fano_picard_numerical_kernel s dim amp
  intro C
  obtain ⟨D, hd, hpos⟩ := liftCurve s q C
  obtain ⟨L, i, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  letI := i
  let M := (Scheme.Modules.pullback q).obj L
  letI : Stacks.Ample.IsInvertibleModule X L := i.toAlgebraicGeometry
  letI invM : Stacks.Ample.IsInvertibleModule Y M := AlgebraicGeometry.isInvertible_pullbackObj q L
  have zero : Y.picardClass M invM = 0 :=
    (Stacks.SheafOfModules.pullbackPicardHom_picardClass q L i).symm.trans hc
  have eq := MMP.Mori.ProperCurve.degree_pullback (sY := s) q rfl D L
  have him : IsProperCurve s (q D.point) := hd ▸ C.isProperCurve
  rw [dif_pos him, show (⟨q D.point, him⟩ : ProperCurve s) = C from ProperCurve.ext hd] at eq
  change D.degree k M = _ at eq
  rw [← curvePicardDegree_class (q ≫ s) D M, zero, map_zero] at eq
  exact (curvePicardDegree_class s C L).trans
    ((mul_eq_zero.mp eq.symm).resolve_left (Int.natCast_pos.mpr hpos).ne')

open HomogeneousLocalization AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.RingTheory.HomogeneousQuotient Stacks.AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

private lemma chartKernel {S B σ τ : Type u} [CommRing S] [CommRing B]
    [SetLike σ S] [AddSubgroupClass σ S] [SetLike τ B] [AddSubgroupClass τ B]
    (D : ℕ → σ) (E : ℕ → τ) [GradedRing D] [GradedRing E] (φ : D →+*ᵍ E)
    (irr : HomogeneousIdeal.irrelevant E ≤ (HomogeneousIdeal.irrelevant D).map φ)
    {g : S} (hg : g ∈ D 1) {d : ℕ} (t : D (d • 1))
    (ker : RingHom.ker (φ : S →+* B) = Ideal.span {(t : S)}) :
    RingHom.ker ((Proj.map φ irr).app (Proj.basicOpen D g)).hom =
      Ideal.span {chartFraction D hg d t} := by
  have ht : (t : S) ∈ D d := by simpa using t.2
  letI := Stacks.ProjQuotientChartIdeal.isIso_awayToSection hg Nat.one_pos
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (Proj.awayToSection D g)).2 x
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective D hg z
    have hz := (Stacks.ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff
      φ irr hg Nat.one_pos _).1 hx
    obtain ⟨b,hb⟩ := (HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff φ hg n a ha).1 hz
    rw [ker] at hb
    have hb' : g^(b+d)*a ∈ Ideal.span {(t : S)} := by
      rw [show g^(b+d)*a = g^d*(g^b*a) by ring]
      exact Ideal.mul_mem_left _ _ hb
    have hn : a ∈ D n := by simpa using ha
    have hbd : g^(b+d) ∈ D (b+d) := by simpa using SetLike.pow_mem_graded (b+d) hg
    have hba : g^(b+d)*a ∈ D (b+n+d) := by
      rw [show b+n+d = (b+d)+n by omega]
      exact SetLike.mul_mem_graded hbd hn
    obtain ⟨c,hc,eq⟩ := Stacks.GradedRing.exists_mem_mul_eq_of_mem_span_singleton D ht hba hb'
    change chartFraction D hg n ⟨a,ha⟩ ∈ _
    rw [chartFraction_eq_mul_of_mul_eq D hg t ⟨c,by simpa using hc⟩ ⟨a,ha⟩ eq.symm]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rintro _ rfl
    apply (Stacks.ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff φ irr hg Nat.one_pos _).2
    apply (HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff φ hg d (t : S) t.2).2
    exact ⟨0, by rw [pow_zero, one_mul, ker]; exact Ideal.mem_span_singleton_self _⟩

namespace SexticEquation
variable {k : Type u} [Field k] (F : SexticEquation k)
private abbrev Poly (k : Type u) [Field k] := MvPolynomial (Fin 5) k
private abbrev D (k : Type u) [Field k] := polyGrading k 4

private lemma weight_pos : ∀ i : Fin 5, 0 < sexticWeights i := by decide

private def substitute : Poly k →ₐ[k] Poly k :=
  aeval (fun i : Fin 5 => X i ^ sexticWeights i)

private theorem substitute_mem {p : Poly k} {n : ℕ} (hp : p.IsWeightedHomogeneous sexticWeights n) :
    substitute p ∈ D k n :=
  MvPolynomial.aeval_mem_of_isWeightedHomogeneous (D k) (fun i => X i ^ sexticWeights i)
    sexticWeights (fun i => by
      simpa using SetLike.pow_mem_graded (A := D k) (sexticWeights i) (ProjPolyChart.X_mem_one k 4 i)) hp

private theorem extendEvaluation {K : Type u} [Field K] [IsAlgClosed K] (e : Poly k →+* K) :
    ∃ b : Poly k →+* K, b.comp substitute.toRingHom = e := by
  choose z hz using fun i : Fin 5 => IsAlgClosed.exists_pow_nat_eq (e (X i))
    (weight_pos i)
  refine ⟨eval₂Hom (e.comp C) z, ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [substitute]
  · intro i
    simpa [substitute] using hz i

private theorem substitute_ne_zero (h : SexticAdmissible F) : substitute F.polynomial ≠ 0 := by
  let K := AlgebraicClosure (FractionRing (Poly k))
  let e := (algebraMap (FractionRing (Poly k)) K).comp (algebraMap (Poly k) (FractionRing (Poly k)))
  obtain ⟨b,hb⟩ := extendEvaluation e
  have inj : Function.Injective e := (algebraMap (FractionRing (Poly k)) K).injective.comp
    (IsFractionRing.injective (Poly k) (FractionRing (Poly k)))
  intro eq
  exact F.polynomial_ne_zero h (inj (by rw [← hb, RingHom.comp_apply]; simpa using congrArg b eq))

private def ordinaryPolynomial : D k 6 := ⟨substitute F.polynomial, substitute_mem F.homogeneous⟩
private def ordinaryIdeal : HomogeneousIdeal (D k) :=
  ⟨Ideal.span {(F.ordinaryPolynomial : Poly k)}, Ideal.homogeneous_span _ _ (by
    rintro p (rfl : p = _)
    exact ⟨6, F.ordinaryPolynomial.2⟩)⟩
private abbrev B := Poly k ⧸ F.ordinaryIdeal.toIdeal
private abbrev E := quotientGrading (D k) F.ordinaryIdeal
private abbrev π := quotientMk (D k) F.ordinaryIdeal
private abbrev j := Proj.map F.π (Proj.irrelevant_le_map_of_surjective F.π Ideal.Quotient.mk_surjective)

private theorem ordinaryImage : F.j.ker = ordinarySexticIdeal F.ordinaryPolynomial := by
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (D k) (ProjTwistRank.degreeOneCover_polyGrading k 4) (6 : ℤ)
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun v : D k 1 =>
    (⟨Proj.basicOpen (D k) (v : Poly k), Proj.isAffineOpen_basicOpen _ _ v.2 Nat.one_pos⟩ :
      (AlgebraicGeometry.Proj (D k)).affineOpens)) ?_ fun v => ?_
  · exact ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top _ (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top _ _)
  · let t := F.ordinaryPolynomial
    have ht : (t : Poly k) ∈ D k (6 • 1) := t.2
    rw [Scheme.Hom.ker_apply, chartKernel (D k) F.E F.π _ v.2 ⟨t,ht⟩ (ker_quotientMk _ _)]
    exact (zeroScheme_degreeSection_ideal_basicOpen_of_degree_eq (D k) v.2 Nat.one_pos 6
      (by decide) t ht).symm

private theorem comparisonCyclic (h : SexticAdmissible F) : IsAddCyclic (AlgebraicGeometry.Proj F.E).picardGroup := by
  let Y := AlgebraicGeometry.Proj F.E
  let J := ordinarySexticIdeal F.ordinaryPolynomial
  letI : IsClosedImmersion F.j := Proj.isClosedImmersion_map_of_surjective' F.π Ideal.Quotient.mk_surjective
  have eq : J.subschemeι.ker = F.j.ker := J.ker_subschemeι.trans F.ordinaryImage.symm
  let a := IsClosedImmersion.lift J.subschemeι F.j eq.le
  letI : IsIso a := IsClosedImmersion.isIso_lift J.subschemeι F.j eq
  let p := Stacks.Picard.schemePullbackClassHom a
  have onto : Function.Surjective p := by
    intro c
    refine ⟨Stacks.Picard.schemePullbackClass (inv a) c, ?_⟩
    change Stacks.Picard.schemePullbackClass a _ = _
    rw [Stacks.Picard.schemePullbackClass_comp, IsIso.hom_inv_id, Stacks.Picard.schemePullbackClass_id]
  letI : IsAddCyclic (AlgebraicGeometry.Proj (D k)).picardGroup := isAddCyclic_of_surjective
    (Stacks.PicardUFD.twistPicardHom k 4) (Stacks.PicardUFD.twistPicardHom_surjective_general k 4)
  letI : IsAddCyclic J.subscheme.picardGroup := isAddCyclic_of_surjective _
    (ordinarySextic_picardSurjective F.ordinaryPolynomial (F.substitute_ne_zero h))
  exact isAddCyclic_of_surjective p onto

private def powerSubstitution : F.coordinateRing →ₐ[k] F.B :=
  Ideal.quotientMapₐ F.ordinaryIdeal.toIdeal substitute (Ideal.span_le.mpr (by
    rintro p (rfl : p = F.polynomial)
    exact Ideal.mem_span_singleton_self _))

private def comparisonHom : F.grading →+*ᵍ F.E where
  __ := F.powerSubstitution.toRingHom
  map_mem hp := by
    obtain ⟨p, homogeneous, rfl⟩ := (mem_quotientGrading_iff _ F.ideal).1 hp
    exact quotientGrading_mk_mem (D k) F.ordinaryIdeal (substitute_mem homogeneous)

private theorem comparisonDomain : ProjShared.mapDomain F.grading F.E F.comparisonHom = ⊤ := by
  apply top_le_iff.mp
  intro y _
  have cover := ProjPolyChart.iSup_basicOpen_X_eq_top k 4
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover.symm ▸ Opens.mem_top (F.j y))
  have hy : F.π (X i) ∉ y.asHomogeneousIdeal := hi
  refine (ProjShared.mem_mapDomain_iff _ _ _ _).2
    ⟨sexticWeights i, F.coordinate i, weight_pos i, F.coordinate_mem i, ?_⟩
  have e : F.comparisonHom (F.coordinate i) = (F.π (X i)) ^ sexticWeights i := by
    change Ideal.Quotient.mk _ (substitute (X i)) = _
    simp [substitute]
  rw [e]
  exact fun hm => hy (y.isPrime.mem_of_pow_mem _ hm)

private abbrev comparison := RelativeProj.mapHomOfTop _ _ F.comparisonHom F.comparisonDomain

private theorem comparisonProper : IsProper F.comparison := by
  letI := F.isProper_toSpec
  letI : Module.Finite k (F.E 0) := Module.Finite.iff_fg.mpr
    ((homogeneousSubmodule_fg (Fin 5) k 0).map (F.ordinaryIdeal.toIdeal.restrictScalars k).mkQ)
  have triangle : F.comparison ≫ F.toSpec =
      Proj.toSpecZero F.E ≫ Spec.map (CommRingCat.ofHom (algebraMap k (F.E 0))) := by
    rw [toSpec, ← Category.assoc, RelativeProj.mapHomOfTop_toSpecZero, Category.assoc,
      ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext ?_)
    change ((RelativeProj.zeroHom F.grading F.E F.comparisonHom
      (algebraMap k (F.grading 0) c)) : F.B) = ((algebraMap k (F.E 0) c) : F.B)
    rw [RelativeProj.coe_zeroHom_apply, SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
    exact F.powerSubstitution.commutes c
  letI : IsProper (F.comparison ≫ F.toSpec) := triangle ▸ Proj.isProper_toSpecZero_comp_algebraMap F.E
  exact IsProper.of_comp F.comparison F.toSpec

private theorem comparisonSurjective : Surjective F.comparison := by
  constructor
  intro x
  let I := x.asHomogeneousIdeal.toIdeal
  letI : I.IsPrime := x.isPrime
  let K := AlgebraicClosure I.ResidueField
  let e := (algebraMap I.ResidueField K).comp (algebraMap F.coordinateRing I.ResidueField)
  let m := Ideal.Quotient.mk F.ideal.toIdeal
  obtain ⟨b, hb⟩ := extendEvaluation (e.comp m)
  have eval (p : Poly k) : b (substitute p) = e (m p) := RingHom.congr_fun hb p
  let l : F.B →+* K := Ideal.Quotient.lift _ b (by
    change F.ordinaryIdeal.toIdeal ≤ RingHom.ker b
    refine Ideal.span_le.mpr ?_
    rintro p (rfl : p = F.ordinaryPolynomial.val)
    change b (substitute F.polynomial) = 0
    rw [eval, show m F.polynomial = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _), map_zero])
  have ker (a : F.coordinateRing) : l (F.comparisonHom a) = 0 ↔ a ∈ I := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    change b (substitute p) = 0 ↔ _
    rw [eval]
    exact ((map_eq_zero_iff _ (algebraMap I.ResidueField K).injective).trans
      (Ideal.algebraMap_residueField_eq_zero (I := I)))
  let J := (RingHom.ker l).homogeneousCore F.E
  have contract : J.comap F.comparisonHom = x.asHomogeneousIdeal :=
    HomogeneousIdeal.ext' fun n a ha => by
      change F.comparisonHom a ∈ J ↔ a ∈ I
      rw [← ker, ← RingHom.mem_ker]
      exact ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ _ h, fun h =>
        Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, F.comparisonHom.map_mem ha⟩ h⟩
  obtain ⟨i, hi⟩ := F.exists_coordinate_notMem x
  have relevant : ¬ HomogeneousIdeal.irrelevant F.E ≤ J := by
    intro hle
    apply hi
    rw [← contract]
    exact hle (HomogeneousIdeal.mem_irrelevant_of_mem F.E (weight_pos i)
      (F.comparisonHom.map_mem (F.coordinate_mem i)))
  let y : AlgebraicGeometry.Proj F.E := ⟨J, (RingHom.ker_isPrime l).homogeneousCore, relevant⟩
  let d := ProjShared.mapDomain F.grading F.E F.comparisonHom
  let a := (Scheme.topIso _).inv ≫ ((AlgebraicGeometry.Proj F.E).isoOfEq F.comparisonDomain.symm).hom
  have val : ((a y).val : AlgebraicGeometry.Proj F.E) = y :=
    congrArg (fun f : AlgebraicGeometry.Proj F.E ⟶ AlgebraicGeometry.Proj F.E => f y)
      (RelativeProj.topIso_inv_isoOfEq_hom_ι _ _ F.comparisonHom F.comparisonDomain)
  refine ⟨y, ProjectiveSpectrum.ext ?_⟩
  change ((ProjTwistChain.mapHom _ _ F.comparisonHom).base (a y)).asHomogeneousIdeal = _
  rw [ProjTwistCompare.mapHom_base_asHomogeneousIdeal, val]
  exact contract

theorem modelPicardCyclic [IsAlgClosed k] [CharZero k] (h : SexticAdmissible F)
    [Stacks.Ample.IsInvertibleModule F.model (sheafDual (canonicalBundle F.toSpec))]
    (amp : Scheme.Modules.IsAmple F.model (sheafDual (canonicalBundle F.toSpec))) :
    IsAddCyclic F.model.picardGroup := by
  letI := F.comparisonCyclic h
  letI := F.comparisonProper
  letI := F.comparisonSurjective
  letI := F.projectiveVariety h
  letI : Smooth F.toSpec := h.2.2
  exact isAddCyclic_of_injective _ (fanoPullbackInjective F.toSpec (F.model_dimension h) amp F.comparison)

end SexticEquation

end
end FanoThreefolds.PanelB.DegreeOne
