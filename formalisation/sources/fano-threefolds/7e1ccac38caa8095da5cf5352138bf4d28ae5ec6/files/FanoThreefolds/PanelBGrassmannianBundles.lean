import FanoThreefolds.PanelBRestartConstructionBoundaryCharts
import FanoThreefolds.PanelBSingleBoundaryPicard
import FanoThreefolds.CubicGeometry
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal
import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.PanelBGrassmannianTangentCuts
import Mathlib.Algebra.MvPolynomial.Nilpotent
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackGenerator

section
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev insideBoundary (k : Type u) [Field k] :
    (pluckerIdeal k).subscheme.IdealSheafData :=
  (formIdeal k 1 (pivotZero k)).comap (pluckerIdeal k).subschemeι

theorem insideBoundary_support {k : Type u} [Field k] (x : (pluckerIdeal k).subscheme) :
    x ∈ (insideBoundary k).support ↔ x ∉ subschemeChart (pluckerIdeal k).subschemeι 0 := by
  rw [insideBoundary, Scheme.IdealSheafData.support_comap]
  exact form_mem_support_iff (pivotZero k) ((pluckerIdeal k).subschemeι x)

/-- The boundary cut on the Grassmannian is the ambient scheme cut by its equations and p01. -/
theorem insideBoundary_iso_over (k : Type u) [Field k] :
    ∃ e : (boundaryIdeal k).subscheme ≅ (insideBoundary k).subscheme,
      e.hom ≫ ((insideBoundary k).subschemeι ≫ (pluckerIdeal k).subschemeι) =
        (boundaryIdeal k).subschemeι := by
  let j := (insideBoundary k).subschemeι ≫ (pluckerIdeal k).subschemeι
  have eq : j.ker = (boundaryIdeal k).subschemeι.ker := by
    change ((insideBoundary k).subschemeι ≫ (pluckerIdeal k).subschemeι).ker = _
    rw [Scheme.IdealSheafData.ker_subschemeι, boundaryIdeal_eq, Scheme.Hom.ker_comp,
      Scheme.IdealSheafData.ker_subschemeι, insideBoundary,
      Stacks.IdealSheaf.map_comap_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι,
      sup_comm]
  let f := IsClosedImmersion.lift j (boundaryIdeal k).subschemeι eq.le
  letI : IsIso f := IsClosedImmersion.isIso_lift j (boundaryIdeal k).subschemeι eq
  exact ⟨asIso f, IsClosedImmersion.lift_fac j (boundaryIdeal k).subschemeι eq.le⟩

theorem insideBoundary_isIntegral (k : Type u) [Field k] [CharZero k] :
    IsIntegral (insideBoundary k).subscheme := by
  letI := boundary_isIntegral k
  obtain ⟨e, _⟩ := insideBoundary_iso_over k
  exact IsIntegral.of_isIso e.hom

theorem insideBoundary_cartier (k : Type u) [Field k] [CharZero k] :
    Stacks.Divisors.IsEffectiveCartierDivisor (insideBoundary k) := by
  let G := (pluckerIdeal k).subscheme
  let j := (pluckerIdeal k).subschemeι
  let T := twistingSheaf (polyGrading k 9) (1 : ℤ)
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 9) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 9) (1 : ℤ)
  let H := (Scheme.Modules.pullback j).obj T
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible G.sheaf.obj G.ringCatSheaf.property H :=
    isInvertible_pullbackObj j T
  let z := degreeSection (polyGrading k 9) 1 (pivotZero k)
  let w := pullbackGlobalSections j T z
  letI : IsIntegral G := plucker_isIntegral k
  have eqn : insideBoundary k = zeroScheme G H w := (Stacks.Divisors.zeroScheme_pullback j T z).symm
  rw [eqn]
  apply isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := G) H w
  intro hz
  obtain ⟨x, hx⟩ := ambient_all_pivots (k := k)
  have bot : insideBoundary k = ⊥ := by
    rw [eqn, hz]
    exact AlgebraicGeometry.zeroScheme_zero (X := G) H
  exact (insideBoundary_support x).mp (by rw [bot, Scheme.IdealSheafData.support_bot]; trivial) (hx 0)

private theorem normal_of_projective_charts {k : Type u} [Field k] {n : ℕ}
    {G : Scheme.{u}} (j : G ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (hn : ∀ t : Fin (n + 1), IsNormalRing Γ(G, subschemeChart j t)) : IsNormal G := by
  let U : ULift.{u} (Fin (n + 1)) → G.affineOpens := fun t =>
    ⟨subschemeChart j t.down, isAffineOpen_subschemeChart j t.down⟩
  have criterion : (∃ (I : Type u) (V : I → G.affineOpens),
      IsOpenCover (fun i => (V i : G.Opens)) ∧ ∀ i, IsNormalRing Γ(G, V i)) ↔ IsNormal G :=
    (isNormal_tfae G).out 3 1 rfl rfl
  exact criterion.mp ⟨ULift.{u} (Fin (n + 1)), U,
    IsOpenCover.mk ((ULift.down_surjective.iSup_comp (subschemeChart j)).trans
      (iSup_subschemeChart_eq_top j)), fun t => hn t.down⟩

private theorem normal_of_polynomial_coordinates {k σ R : Type u} [Field k] [CommRing R]
    (e : MvPolynomial σ k ≃+* R) : IsNormalRing R :=
  IsNormalRing.congr e (IsNormalRing.of_isIntegrallyClosed (MvPolynomial σ k))

set_option maxHeartbeats 600000 in
theorem plucker_normal (k : Type u) [Field k] [CharZero k] : IsNormal (pluckerIdeal k).subscheme :=
  normal_of_projective_charts (k := k) (n := 9) (pluckerIdeal k).subschemeι
    (fun t => normal_of_polynomial_coordinates (k := k) (σ := Variables.{u} t) (ambientChartEquiv k t))

/-- The integral Cartier boundary itself generates the integral Picard group. -/
theorem plucker_picard_cyclic (k : Type u) [Field k] [CharZero k] :
    ∃ g : (pluckerIdeal k).subscheme.picardGroup,
      Function.Surjective (zmultiplesHom (pluckerIdeal k).subscheme.picardGroup g) := by
  classical
  let G := (pluckerIdeal k).subscheme
  let E := insideBoundary k
  let U := subschemeChart (pluckerIdeal k).subschemeι 0
  letI : IsIntegral G := plucker_isIntegral k
  letI : IsNormal G := plucker_normal k
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading k 9)) :=
    Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  letI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian (pluckerIdeal k).subschemeι
  letI : IsIntegral E.subscheme := insideBoundary_isIntegral k
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E := insideBoundary_cartier k
  have comp : E.support.compl = U := by
    ext x
    change (x ∉ (insideBoundary k).support) ↔ x ∈ subschemeChart (pluckerIdeal k).subschemeι 0
    rw [insideBoundary_support, not_not]
  let e := (ambientChartEquiv k 0).trans U.topIso.symm.commRingCatIsoToRingEquiv
  refine ⟨Stacks.Divisors.picardClass E, picard_generated_of_affine_factorial_complement E ?_ ?_ ?_⟩
  · rw [comp]; exact isAffineOpen_subschemeChart (pluckerIdeal k).subschemeι 0
  · rw [comp]; exact e.symm.toMulEquiv.isDomain _
  · rw [comp]; exact e.toMulEquiv.uniqueFactorizationMonoid inferInstance

end FanoThreefolds.PanelB.Plucker
end

section
section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection degreeSection_zero)
universe u
namespace FanoThreefolds.PanelB
open LinearSection
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The Schubert line has ambient coordinates [s:t:0:⋯:0] over the original field. -/
noncomputable def pluckerLineForms (k : Type u) [Field k] : Fin 10 → One k 1 :=
  ![variableForm k 1 0,variableForm k 1 1,0,0,0,0,0,0,0,0]

theorem pluckerLineForms_span (k : Type u) [Field k] :
    Submodule.span k (Set.range (pluckerLineForms k)) = ⊤ := by
  apply top_unique
  rw [← (variableBasis k 1).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  rw [variableBasis_apply]
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

noncomputable abbrev pluckerLineAmbient (k : Type u) [Field k] :=
  embedding (pluckerLineForms k) (pluckerLineForms_span k)

theorem pluckerLineForms_kill (k : Type u) [Field k] (i : Fin 5) :
    restrictForm (pluckerLineForms k) (pluckerQuadrics k i) = 0 := by
  apply Subtype.ext
  change substitution (pluckerLineForms k) (pluckerQuadrics k i).val = 0
  fin_cases i <;> simp [pluckerQuadrics,threeTermQuadric,substitution_X,pluckerLineForms]

theorem pluckerIdeal_le_pluckerLine_kernel (k : Type u) [Field k] :
    pluckerIdeal k ≤ (pluckerLineAmbient k).ker := by
  let f := pluckerLineAmbient k
  apply iSup_le
  intro i
  rw [← Scheme.IdealSheafData.map_bot,Scheme.IdealSheafData.le_map_iff_comap_le]
  change (equationIdeal 9 2 (pluckerQuadrics k i)).comap f ≤ ⊥
  rw [equation_comap,pluckerLineForms_kill]
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let T : P.Modules := twistingSheaf (polyGrading k 1) (2 : ℤ)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) 2
  simp only [equationIdeal,degreeSection_zero]
  exact (AlgebraicGeometry.zeroScheme_zero (X := P) T).le

noncomputable def pluckerLine (k : Type u) [Field k] :
    AlgebraicGeometry.Proj (polyGrading k 1) ⟶ (pluckerIdeal k).subscheme :=
  IsClosedImmersion.lift (pluckerIdeal k).subschemeι (pluckerLineAmbient k)
    (by rw [Scheme.IdealSheafData.ker_subschemeι]; exact pluckerIdeal_le_pluckerLine_kernel k)

@[reassoc] theorem pluckerLine_ι (k : Type u) [Field k] :
    pluckerLine k ≫ (pluckerIdeal k).subschemeι = pluckerLineAmbient k :=
  IsClosedImmersion.lift_fac _ _ _

theorem pluckerLine_isClosedImmersion (k : Type u) [Field k] : IsClosedImmersion (pluckerLine k) := by
  letI : IsClosedImmersion (pluckerLine k ≫ (pluckerIdeal k).subschemeι) := by
    rw [pluckerLine_ι]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (pluckerLine k) (pluckerIdeal k).subschemeι

theorem pluckerLine_over (k : Type u) [Field k] :
    pluckerLine k ≫ (pluckerIdeal k).subschemeι ≫ projToSpecCoeff k 9 = projToSpecCoeff k 1 := by
  rw [pluckerLine_ι_assoc]
  exact embedding_over _ _

noncomputable def pluckerLine_twist (k : Type u) [Field k] (n : ℤ) :
    (Scheme.Modules.pullback (pluckerLine k)).obj
      ((Scheme.Modules.pullback (pluckerIdeal k).subschemeι).obj (twistingSheaf (polyGrading k 9) n)) ≅
    twistingSheaf (polyGrading k 1) n :=
  (Scheme.Modules.pullbackComp (pluckerLine k) (pluckerIdeal k).subschemeι).app _ ≪≫
    (Scheme.Modules.pullbackCongr (pluckerLine_ι k)).app _ ≪≫
    twistIso (pluckerLineForms k) (pluckerLineForms_span k) n

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelB
open Plucker

noncomputable abbrev grassmannStructure (k : Type u) [Field k] := (pluckerIdeal k).subschemeι ≫ projToSpecCoeff k 9

noncomputable abbrev grassmannChart (k : Type u) [Field k] (t : Fin 10) :=
  subschemeChart (pluckerIdeal k).subschemeι t

noncomputable def grassmannChartPolynomial (k : Type u) [Field k] (t : Fin 10) :
    MvPolynomial (Fin 6) k ≃+* Γ((pluckerIdeal k).subscheme,grassmannChart k t) :=
  (sixVariableEquiv k t).symm.toRingEquiv.trans (ambientChartEquiv k t)

theorem ambientChartEquiv_chartMap {k : Type u} [Field k] (t : Fin 10)
    (x : MvPolynomial (Fin 9) k) :
    ambientChartEquiv k t (chartMap k t x) = chartPresentation (pluckerIdeal k).subschemeι t x := by
  exact congrArg (fun v =>
    (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective (pluckerIdeal k).subschemeι t))
      (Ideal.quotEquivOfEq (chartMap_kernel k t) v))
    (RingHom.quotientKerEquivOfSurjective_symm_apply (f := (chartMap k t).toRingHom)
      (sectionChartMap_surjective k t) x)

theorem ambientChartEquiv_minor {k : Type u} [Field k] (t j : Fin 10) :
    ambientChartEquiv k t (matrixMinors (universal k t) j) = coordinates k t j := by
  have e := DFunLike.congr_fun (chartMap_dehom k t) (X j)
  change chartMap k t (dehomCoeff k t (X j)) = (aeval (matrixMinors (universal k t))) (X j) at e
  rw [MvPolynomial.aeval_X] at e
  exact (congrArg (ambientChartEquiv k t) e.symm).trans (ambientChartEquiv_chartMap t _)

theorem grassmannChartPolynomial_C {k : Type u} [Field k] (t : Fin 10) (a : k) :
    grassmannChartPolynomial k t (C a) =
      ((grassmannStructure k).appLE ⊤ (grassmannChart k t) le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) := by
  change ambientChartEquiv k t ((sixVariableEquiv k t).symm (algebraMap k _ a)) = _
  rw [AlgEquiv.commutes,← (chartMap k t).commutes,ambientChartEquiv_chartMap]
  exact chartPresentation_C (pluckerIdeal k).subschemeι t a

noncomputable def grassmannCoordinates (k : Type u) [Field k] (t : Fin 10) (i : Fin 6) :
    Γ((pluckerIdeal k).subscheme,grassmannChart k t) :=
  permutePairCoordinates (pivotPermutation t) (coordinates k t) (chartFreeIndex i)

theorem grassmannChartPolynomial_X {k : Type u} [Field k] (t : Fin 10) (i : Fin 6) :
    grassmannChartPolynomial k t (X i) = grassmannCoordinates k t i := by
  change ambientChartEquiv k t ((sixVariableEquiv k t).symm (X i)) = _
  rw [← sixVariableEquiv_normalizedMinor t i,AlgEquiv.symm_apply_apply]
  unfold grassmannCoordinates permutePairCoordinates
  generalize pivotPermutation t (pairs (chartFreeIndex i)).val.1 = a
  generalize pivotPermutation t (pairs (chartFreeIndex i)).val.2 = b
  fin_cases a <;> fin_cases b <;> simp [entries,ambientChartEquiv_minor]

/-- Constants use the very same structure morphism as the geometric sheaf of differentials.
Changing from k to Γ(Spec k,⊤) only transports coefficients by the standard ring isomorphism. -/
noncomputable def grassmannChartBaseAlgEquiv (k : Type u) [Field k] (t : Fin 10) :
    letI := ((grassmannStructure k).appLE ⊤ (grassmannChart k t) le_top).hom.toAlgebra
    MvPolynomial (Fin 6) Γ(Spec (.of k),⊤) ≃ₐ[Γ(Spec (.of k),⊤)]
      Γ((pluckerIdeal k).subscheme,grassmannChart k t) := by
  letI := ((grassmannStructure k).appLE ⊤ (grassmannChart k t) le_top).hom.toAlgebra
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  refine AlgEquiv.ofRingEquiv (f := (MvPolynomial.mapEquiv (Fin 6) e).trans (grassmannChartPolynomial k t)) ?_
  intro a
  change grassmannChartPolynomial k t (MvPolynomial.map e.toRingHom (C a)) = _
  rw [MvPolynomial.map_C,grassmannChartPolynomial_C]
  change ((grassmannStructure k).appLE ⊤ (grassmannChart k t) le_top).hom (e.symm (e a)) = _
  rw [e.symm_apply_apply]
  rfl

theorem grassmannChartBaseAlgEquiv_X {k : Type u} [Field k] (t : Fin 10) (i : Fin 6) :
    letI := ((grassmannStructure k).appLE ⊤ (grassmannChart k t) le_top).hom.toAlgebra
    grassmannChartBaseAlgEquiv k t (X i) = grassmannCoordinates k t i := by
  letI := ((grassmannStructure k).appLE ⊤ (grassmannChart k t) le_top).hom.toAlgebra
  change grassmannChartPolynomial k t (MvPolynomial.map _ (X i)) = _
  rw [MvPolynomial.map_X,grassmannChartPolynomial_X]

noncomputable def grassmannChartCanonicalForm (k : Type u) [Field k] (t : Fin 10) :=
  coordinateTopForm (grassmannStructure k) (grassmannCoordinates k t)

/-- A free generator for the *actual six-form sheaf* on each of the ten standard Plücker charts. -/
theorem grassmannCanonicalForm_smul_bijective {k : Type u} [Field k] (t : Fin 10) :
    Function.Bijective fun a : Γ((pluckerIdeal k).subscheme,grassmannChart k t) =>
      a • grassmannChartCanonicalForm k t := by
  letI := ((grassmannStructure k).appLE ⊤ (grassmannChart k t) le_top).hom.toAlgebra
  let e := grassmannChartBaseAlgEquiv k t
  have h := coordinateTopForm_smul_bijective (grassmannStructure k)
    (isAffineOpen_subschemeChart (pluckerIdeal k).subschemeι t)
    (isAffineOpen_top (Spec (.of k))) le_top e.symm
  simpa only [AlgEquiv.symm_symm,grassmannChartBaseAlgEquiv_X,grassmannChartCanonicalForm,e] using h

/-- Every chart unit comes from the original field. -/
theorem grassmannChart_unit_is_constant {k : Type u} [Field k] (t : Fin 10)
    (a : Γ((pluckerIdeal k).subscheme,grassmannChart k t)) (h : IsUnit a) :
    ∃ c : kˣ, grassmannChartPolynomial k t (C c.val) = a := by
  let e := grassmannChartPolynomial k t
  obtain ⟨x,hx,eqn⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (h.map e.symm.toMonoidHom)
  refine ⟨hx.unit,?_⟩
  change e (C hx.unit.val) = a
  rw [hx.unit_spec]
  change e.symm a = C x at eqn
  exact (congrArg e eqn.symm).trans (e.apply_symm_apply a)

/-- Once the two regular chart frames are compared, any integer exponent is detected on the
actual nonempty overlap. A positive power of a nonunit coordinate cannot equal a chart unit. -/
theorem exponent_zero_of_power_lifts_to_unit {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (inj : Function.Injective φ) (x : R) (nx : ¬ IsUnit x)
    (z : Sˣ) (hx : φ x = z.val) (m : ℤ) (a : Rˣ)
    (hm : z^m = Units.map φ.toMonoidHom a) : m = 0 := by
  have no (n : ℕ) (unit : Rˣ) (e : (z^(n+1) : Sˣ) = Units.map φ.toMonoidHom unit) : False := by
    have eqn : x ^ (n+1) = unit.val := inj (by
      rw [map_pow,hx]
      exact congrArg Units.val e)
    exact nx (isUnit_pow_succ_iff.mp (eqn.symm ▸ unit.isUnit))
  cases m with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ n =>
      exact (no n a ((zpow_natCast z (n+1)).symm.trans hm)).elim
  | negSucc n =>
    exact (no n a⁻¹ (by simpa using congrArg (fun v : Sˣ => v⁻¹) hm)).elim

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelB
open Plucker
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

noncomputable abbrev projectiveChart (k : Type u) [Field k] (i : Fin 10) :=
  Proj.basicOpen (polyGrading k 9) (X i)
noncomputable abbrev ambientRatio (k : Type u) [Field k] (i j : Fin 10) :=
  sectionsChartEquiv k i (dehomCoeff k i (X j))
noncomputable abbrev resRing {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) :=
  (Y.presheaf.map (homOfLE h).op).hom

private theorem ambientRatio_val {k : Type u} [Field k] (i j : Fin 10) (x : projectiveChart k i) :
    ((ambientRatio k i j).1 x).val =
      Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i,x.2⟩ := by
  letI : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
  by_cases eqn : j = i
  · subst j
    rw [ambientRatio,dehomCoeff_X_self,map_one]
    change (1 : HomogeneousLocalization.AtPrime (polyGrading k 9) x.1.asHomogeneousIdeal.toIdeal).val = _
    rw [HomogeneousLocalization.val_one,← Localization.mk_one]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq eqn
  rw [ambientRatio,dehomCoeff_X_succAbove]
  change (((Proj.basicOpenIsoAway (polyGrading k 9) (X i) (X_mem_degree_one k i)
      (by decide : 0 < 1)).commRingCatIsoToRingEquiv
      (chartRingEquiv k i (X v))).1 x).val = _
  rw [Stacks.PicardUFD.chartRingEquiv_X]
  change Localization.mk (X (i.succAbove v) ^ 1) ⟨X i ^ 1,_⟩ = _
  simp

private theorem fraction_chain {R : Type*} [CommMonoid R] {S : Submonoid R}
    (a : R) (b c : S) :
    Localization.mk a c = Localization.mk (b : R) c * Localization.mk a b := by
  rw [Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (mul_assoc (c : R) (b : R) a))

set_option maxHeartbeats 500000 in
/-- X_b/X_j=(X_i/X_j)(X_b/X_i) as regular *functions on the actual projective overlap*,
including when the numerator vanishes. -/
theorem ambientRatio_overlap {k : Type u} [Field k] (i j b : Fin 10) :
    let C := projectiveChart k i ⊓ projectiveChart k j
    resRing (show C ≤ projectiveChart k j from inf_le_right) (ambientRatio k j b) =
      resRing (show C ≤ projectiveChart k j from inf_le_right) (ambientRatio k j i) *
      resRing (show C ≤ projectiveChart k i from inf_le_left) (ambientRatio k i b) := by
  intro C
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective _
  change ((ambientRatio k j b).1 ⟨x.1,x.2.2⟩).val =
    ((ambientRatio k j i).1 ⟨x.1,x.2.2⟩ * (ambientRatio k i b).1 ⟨x.1,x.2.1⟩).val
  let xi : projectiveChart k i := ⟨x.1,x.2.1⟩
  let xj : projectiveChart k j := ⟨x.1,x.2.2⟩
  rw [HomogeneousLocalization.val_mul]
  refine (ambientRatio_val j b xj).trans (Eq.trans ?_
    (congrArg₂ (· * ·) (ambientRatio_val j i xj).symm (ambientRatio_val i b xi).symm))
  exact fraction_chain _ _ _

noncomputable abbrev grassmannOverlap (k : Type u) [Field k] := grassmannChart k 0 ⊓ grassmannChart k 1

private theorem restrict_coordinate_from_ambient {k : Type u} [Field k] (j b : Fin 10)
    {W : (AlgebraicGeometry.Proj (polyGrading k 9)).Opens} (h : W ≤ projectiveChart k j) :
    resRing (show (pluckerIdeal k).subschemeι ⁻¹ᵁ W ≤ grassmannChart k j from
      (TopologicalSpace.Opens.map _).monotone h) (coordinates k j b) =
      ((pluckerIdeal k).subschemeι.app W).hom (resRing h (ambientRatio k j b)) := by
  let i := (pluckerIdeal k).subschemeι
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (i.naturality (homOfLE h).op))
    (ambientRatio k j b)).symm

noncomputable abbrev grassmannOverlapZero {k : Type u} [Field k] :=
  resRing (show grassmannOverlap k ≤ grassmannChart k 0 from inf_le_left)
noncomputable abbrev grassmannOverlapOne {k : Type u} [Field k] :=
  resRing (show grassmannOverlap k ≤ grassmannChart k 1 from inf_le_right)

theorem grassmannCoordinates_overlap {k : Type u} [Field k] (b : Fin 10) :
    grassmannOverlapOne (coordinates k 1 b) =
      grassmannOverlapOne (coordinates k 1 0) * grassmannOverlapZero (coordinates k 0 b) := by
  let W := projectiveChart k 0 ⊓ projectiveChart k 1
  let f := ((pluckerIdeal k).subschemeι.app W).hom
  exact (restrict_coordinate_from_ambient (W := W) 1 b inf_le_right).trans
    ((congrArg f (ambientRatio_overlap (k := k) 0 1 b)).trans
      ((map_mul f _ _).trans (congrArg₂ (· * ·)
        (restrict_coordinate_from_ambient (W := W) 1 0 inf_le_right).symm
        (restrict_coordinate_from_ambient (W := W) 0 b inf_le_left).symm)))

noncomputable abbrev grassmannOverlapRatio (k : Type u) [Field k] :=
  grassmannOverlapOne (coordinates k 1 0)
noncomputable def grassmannOverlapUnit (k : Type u) [Field k] : Γ((pluckerIdeal k).subscheme,grassmannOverlap k)ˣ :=
  Units.map ((pluckerIdeal k).subschemeι.app (projectiveChart k 0 ⊓ projectiveChart k 1)).hom.toMonoidHom
    (Stacks.PicardUFD.overlapRatioUnit k 1 (0 : Fin 10) 1)

theorem grassmannOverlapUnit_val {k : Type u} [Field k] :
    (grassmannOverlapUnit k).val = grassmannOverlapRatio k := by
  let W := projectiveChart k 0 ⊓ projectiveChart k 1
  refine Eq.trans ?_ (restrict_coordinate_from_ambient (W := W) 1 0 inf_le_right).symm
  apply congrArg (((pluckerIdeal k).subschemeι.app W).hom)
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective _
  change (Stacks.PicardUFD.ratioFun k 1 (0 : Fin 10) 1 inf_le_left inf_le_right x).val =
    ((ambientRatio k 1 0).1 ⟨x.1,x.2.2⟩).val
  refine Eq.trans ?_ (ambientRatio_val 1 0 (⟨x.1,x.2.2⟩ : projectiveChart k 1)).symm
  letI : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
  have den : (X (0 : Fin 10) : MvPolynomial (Fin 10) k)^0 * X (1 : Fin 10)^1 ∈
      x.1.asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [pow_zero,pow_one,one_mul]
    exact x.2.2
  change Localization.mk ((X (0 : Fin 10) : MvPolynomial (Fin 10) k)^1 * X (1 : Fin 10)^0)
    ⟨_,den⟩ = _
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [pow_zero,pow_one,one_mul,mul_one]

noncomputable abbrev grassmannOverlapVars (k : Type u) [Field k] (i : Fin 6) :=
  grassmannOverlapZero (grassmannCoordinates k 0 i)

theorem grassmannOverlapRatio_eq_inverse {k : Type u} [Field k] :
    grassmannOverlapRatio k * grassmannOverlapVars k 0 = 1 := by
  have h := grassmannCoordinates_overlap (k := k) 1
  change grassmannOverlapOne (coordinates k 1 0) * grassmannOverlapZero (coordinates k 0 1) = 1
  simpa only [coordinate_pivot,map_one] using h.symm

private theorem map_chart_five {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (p : Fin 10 → R) (i : Fin 5) :
    g (five p i) = five (fun j => g (p j)) i := by
  fin_cases i <;> simp [five]

theorem grassmannOverlapZero_coords {k : Type u} [Field k] (j : Fin 10) :
    grassmannOverlapZero (coordinates k 0 j) = chartPluckerPoint (grassmannOverlapVars k) j := by
  let p := fun b => grassmannOverlapZero (coordinates k 0 b)
  have hf (i : Fin 5) : five p i = 0 := by
    change five (fun b => grassmannOverlapZero (coordinates k 0 b)) i = 0
    rw [← map_chart_five,coordinate_equations,map_zero]
  have h0 : p 0 = 1 := by dsimp [p]; rw [coordinate_pivot,map_one]
  have eqn := chartPluckerPoint_coords p h0 hf
  exact congrFun eqn.symm j

theorem grassmannCoordinates_adjacent {k : Type u} [Field k] (i : Fin 6) :
    grassmannOverlapOne (grassmannCoordinates k 1 i) =
      adjacentCoordinates (grassmannOverlapVars k) (grassmannOverlapRatio k) i := by
  rcases subsingleton_or_nontrivial Γ((pluckerIdeal k).subscheme,grassmannOverlap k) with small | large
  · exact small.elim _ _
  letI : Nontrivial Γ((pluckerIdeal k).subscheme,grassmannOverlap k) := large
  let x := grassmannOverlapVars k
  let z := grassmannOverlapRatio k
  have hz : z*x 0=1 := grassmannOverlapRatio_eq_inverse
  let q := fun i => grassmannOverlapOne (coordinates k 1 i)
  have facts (b : Fin 10) : q b = z*chartPluckerPoint x b := by
    rw [← grassmannOverlapZero_coords]
    exact grassmannCoordinates_overlap b
  have rev := adjacentCoordinates_plucker x z hz
  have left : grassmannOverlapOne (grassmannCoordinates k 1 i) =
      permutePairCoordinates (pivotPermutation 1) q (chartFreeIndex i) := by
    unfold grassmannCoordinates
    rw [adjacentPlucker_permutation,adjacentPlucker_permutation]
    fin_cases i <;> simp [q,chartFreeIndex]
  rw [left,adjacentPlucker_permutation]
  have get := congrFun rev (chartFreeIndex i)
  rw [adjacentPlucker_permutation] at get
  fin_cases i <;> simp [facts,chartFreeIndex,chartPluckerPoint,q] at get ⊢ <;>
    first | exact get.symm | linear_combination -get

theorem coordinateTopForm_restrict {X S : Scheme.{u}} (s : X ⟶ S) {U V : X.Opens}
    (h : V ≤ U) (x : Fin 6 → Γ(X,U)) :
    (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) 6).val.map (homOfLE h).op
      (coordinateTopForm s x) = coordinateTopForm s (fun j => resRing h (x j)) := by
  let D := Scheme.Hom.relativeDifferentials s
  let ν := (Scheme.Modules.exteriorGenerator D).val
  let B := (Scheme.Modules.exteriorAlgebra D).toPresheafGradedAlgebra
  let f := (homOfLE h).op
  let δ := Scheme.Hom.universalRelativeDerivation s
  exact (B.homogeneousProd_naturality f 6 (fun i => ν.app (op U) (δ.d (x i)))).trans
    (congrArg (B.homogeneousProd (op V) 6) (funext fun i =>
      ((PresheafOfModules.naturality_apply ν f (δ.d (x i))).symm).trans
        (congrArg (ν.app (op V)) (δ.d_map f (x i)).symm)))

/-- The relative top forms transform by (p01/p02)^5 on the actual adjacent Plücker open. -/
theorem grassmannCanonicalForms_overlap {k : Type u} [Field k] :
    let K := Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (grassmannStructure k)) 6
    K.val.map (homOfLE (show grassmannOverlap k ≤ grassmannChart k 1 from inf_le_right)).op
      (grassmannChartCanonicalForm k 1) =
      (grassmannOverlapRatio k)^5 •
      (show Γ(K,grassmannOverlap k) from
        K.val.map (homOfLE (show grassmannOverlap k ≤ grassmannChart k 0 from inf_le_left)).op
          (grassmannChartCanonicalForm k 0)) := by
  dsimp only [grassmannChartCanonicalForm]
  rw [coordinateTopForm_restrict,coordinateTopForm_restrict]
  have coords : (fun i => grassmannOverlapOne (grassmannCoordinates k 1 i)) =
      adjacentCoordinates (grassmannOverlapVars k) (grassmannOverlapRatio k) :=
    funext grassmannCoordinates_adjacent
  rw [coords]
  have aff : IsAffineOpen (grassmannOverlap k) := by
    change IsAffineOpen ((pluckerIdeal k).subschemeι ⁻¹ᵁ
      (Proj.basicOpen (polyGrading k 9) (X (0 : Fin 10)) ⊓ Proj.basicOpen (polyGrading k 9) (X 1)))
    rw [← Proj.basicOpen_mul]
    apply IsAffineOpen.preimage
    exact Proj.isAffineOpen_basicOpen (polyGrading k 9) _
      (show X (0 : Fin 10) * X 1 ∈ polyGrading k 9 (1+1) from
        SetLike.mul_mem_graded (X_mem_degree_one k 0) (X_mem_degree_one k 1)) (by decide)
  exact coordinateTopForm_adjacent _ aff _ _ grassmannOverlapRatio_eq_inverse

end FanoThreefolds.PanelB
end
end

