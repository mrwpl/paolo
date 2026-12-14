import FanoThreefolds.SexticConstructionCharts
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveIrreducibleEquation
import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import StacksFrontier.AlgebraicGeometry.PolarizedAlgebraization.ProjFlat
import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.ProjectiveGeneralLinearTwoDimension
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayDegreeOneLaurent

open AlgebraicGeometry MvPolynomial
universe u
namespace FanoThreefolds.PanelB.DegreeOne.SexticEquation
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem finite_zeroPiece {R : Type u} [CommRing R] (F : SexticEquation R) :
    Module.Finite R (F.grading 0) := by
  have hfg := weightedHomogeneousSubmodule_fg R sexticWeights (by decide : ∀ i, sexticWeights i ≠ 0) 0
  let q := (F.ideal.toIdeal.restrictScalars R).mkQ
  exact (Module.Finite.iff_fg (N := (weightedHomogeneousSubmodule R sexticWeights 0).map q)).mpr (hfg.map q)

theorem isProper_toSpec {R : Type u} [CommRing R] (F : SexticEquation R) : IsProper F.toSpec := by
  letI := finite_zeroPiece F
  exact Proj.isProper_toSpecZero_comp_algebraMap F.grading

private abbrev Exponent := Fin 5 →₀ ℕ

private def scaleExponent : Exponent →+ Exponent where
  toFun d := Finsupp.equivFunOnFinite.symm (fun i => d i * sexticWeights i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul]

private theorem scaleExponent_injective : Function.Injective scaleExponent := by
  intro a b he
  ext i
  exact Nat.eq_of_mul_eq_mul_right (by decide +revert : 0 < sexticWeights i)
    (congrArg (fun d : Exponent => d i) he)

variable {k : Type u} [Field k]

private def expandWeights : MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 5) k :=
  AddMonoidAlgebra.mapDomainRingHom k scaleExponent

private theorem totalDegree_expandWeights (p : MvPolynomial (Fin 5) k) :
    (expandWeights p).totalDegree = p.weightedTotalDegree sexticWeights := by
  classical
  let e : Exponent ↪ Exponent := ⟨scaleExponent, scaleExponent_injective⟩
  have hs : (expandWeights p).support = p.support.map e :=
    Finsupp.support_mapDomain_embedding e p.coeff
  rw [totalDegree, hs, Finset.sup_map, weightedTotalDegree]
  congr 1
  funext d
  change (scaleExponent d).sum (fun _ v => v) = Finsupp.weight sexticWeights d
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.weight_eq_sum]
  rfl

private lemma weightedDegree_mul {p q : MvPolynomial (Fin 5) k} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p*q).weightedTotalDegree sexticWeights = p.weightedTotalDegree sexticWeights +
      q.weightedTotalDegree sexticWeights := by
  have hinj : Function.Injective (expandWeights (k := k)) :=
    AddMonoidAlgebra.mapDomain_injective scaleExponent_injective
  simp only [← totalDegree_expandWeights, map_mul]
  exact totalDegree_mul_of_isDomain ((map_ne_zero_iff _ hinj).mpr hp) ((map_ne_zero_iff _ hinj).mpr hq)

private lemma weightedDegree_axis_factor (p q : MvPolynomial (Fin 5) k) (i : Fin 5) (m : ℕ)
    (hc : (p*q).coeff (Finsupp.single i m) ≠ 0)
    (hd : p.weightedTotalDegree sexticWeights + q.weightedTotalDegree sexticWeights = m * sexticWeights i) :
    sexticWeights i ∣ p.weightedTotalDegree sexticWeights := by
  classical
  obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.mp (support_mul p q (MvPolynomial.mem_support_iff.mpr hc))
  have hcoord (j) := congrArg (fun f : Exponent => f j) he
  have hs (j) (hj : j ≠ i) : a j = 0 ∧ b j = 0 := by
    have h := hcoord j
    simp [hj] at h
    exact h
  have aeq : a = Finsupp.single i (a i) := by ext j; by_cases h : j = i <;> simp [h, hs]
  have beq : b = Finsupp.single i (b i) := by ext j; by_cases h : j = i <;> simp [h, hs]
  have hab : a i + b i = m := by simpa using hcoord i
  have htotal : a i * sexticWeights i + b i * sexticWeights i = m * sexticWeights i := by rw [← add_mul, hab]
  have h₁ := le_weightedTotalDegree sexticWeights ha
  have h₂ := le_weightedTotalDegree sexticWeights hb
  rw [aeq, Finsupp.weight_single, nsmul_eq_mul] at h₁
  rw [beq, Finsupp.weight_single, nsmul_eq_mul] at h₂
  simp only [Nat.cast_id] at h₁ h₂
  exact ⟨a i, (by rw [mul_comm]; omega)⟩

private lemma isUnit_of_weightedDegree_zero {p : MvPolynomial (Fin 5) k} (hp : p ≠ 0)
    (hd : p.weightedTotalDegree sexticWeights = 0) : IsUnit p := by
  have h := (isWeightedHomogeneous_zero_iff_weightedTotalDegree_eq_zero.mpr hd).weightedHomogeneousComponent_same
  rw [weightedHomogeneousComponent_zero p (by decide : ∀ i, sexticWeights i ≠ 0)] at h
  have hc : p.coeff 0 ≠ 0 := by intro hz; rw [← h, hz, map_zero] at hp; exact hp rfl
  exact h ▸ (isUnit_iff_ne_zero.mpr hc).map C

theorem polynomial_ne_zero (F : SexticEquation k) (h : SexticAdmissible F) : F.polynomial ≠ 0 := by
  intro hz
  exact h.1 (by simp [hz])

/-- The pure powers force either factor's weighted degree to be divisible by both two and three. -/
theorem irreducible_polynomial (F : SexticEquation k) (h : SexticAdmissible F) : Irreducible F.polynomial := by
  have hn := F.polynomial_ne_zero h
  have hd : F.polynomial.weightedTotalDegree sexticWeights = 6 := by
    have h' := F.homogeneous.weighted_total_degree hn
    rw [weightedTotalDegree_coe _ _ hn] at h'
    exact_mod_cast h'
  constructor
  · intro hu
    obtain ⟨a, -, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have hz := (isWeightedHomogeneous_C sexticWeights a).inj_right (ha ▸ hn) (ha ▸ F.homogeneous)
    norm_num at hz
  · intro p q he
    have hpq : p * q ≠ 0 := he ▸ hn
    have hp := left_ne_zero_of_mul hpq
    have hq := right_ne_zero_of_mul hpq
    have hs := (weightedDegree_mul hp hq).symm.trans ((congrArg (weightedTotalDegree sexticWeights) he.symm).trans hd)
    have h2 : 2 ∣ p.weightedTotalDegree sexticWeights := weightedDegree_axis_factor p q 3 3 (he ▸ h.1) hs
    have h3 : 3 ∣ p.weightedTotalDegree sexticWeights := weightedDegree_axis_factor p q 4 2 (he ▸ h.2.1) hs
    rcases (show p.weightedTotalDegree sexticWeights = 0 ∨ q.weightedTotalDegree sexticWeights = 0 by omega) with h0|h0
    exacts [Or.inl (isUnit_of_weightedDegree_zero hp h0), Or.inr (isUnit_of_weightedDegree_zero hq h0)]

theorem coordinateRing_isDomain (F : SexticEquation k) (h : SexticAdmissible F) : IsDomain F.coordinateRing := by
  letI : F.ideal.toIdeal.IsPrime := (Ideal.span_singleton_prime (F.polynomial_ne_zero h)).mpr (F.irreducible_polynomial h).prime
  infer_instance

theorem cone_dimension (F : SexticEquation k) (h : SexticAdmissible F) : ringKrullDim F.coordinateRing = 4 :=
  Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton k (Fin 5) (n := 4) (by simp)
    F.polynomial (F.polynomial_ne_zero h) (F.irreducible_polynomial h).not_isUnit

theorem coordinate_zero_ne (F : SexticEquation k) (h : SexticAdmissible F) : F.coordinate 0 ≠ 0 := by
  intro hz
  have hdvd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz : X 0 ∈ Ideal.span {F.polynomial})
  have hle := totalDegree_le_of_dvd_of_isDomain hdvd (X_ne_zero (R := k) (0 : Fin 5))
  have hlarge := le_totalDegree (MvPolynomial.mem_support_iff.mpr h.1)
  simp only [totalDegree_X] at hle
  simp at hlarge
  omega

theorem model_isIntegral (F : SexticEquation k) (h : SexticAdmissible F) : IsIntegral F.model := by
  letI := F.coordinateRing_isDomain h
  letI : Nonempty F.model := ⟨⟨⊥, by simpa using (inferInstance : (⊥ : Ideal F.coordinateRing).IsPrime),
    fun hle => F.coordinate_zero_ne h (hle (HomogeneousIdeal.mem_irrelevant_of_mem F.grading (i := 1)
      (by decide) (F.coordinate_mem 0)))⟩⟩
  exact ProjectiveSpectrum.Proj.isIntegral_proj_of_isDomain F.grading

theorem projectiveVariety (F : SexticEquation k) (h : SexticAdmissible F) :
    IsProjectiveVariety k F.toSpec := by
  letI := F.model_isIntegral h
  letI := F.isProper_toSpec
  letI := F.invertible_twist h 1
  letI : IsVariety k F.toSpec := IsVariety.mk
  exact (isProjectiveVariety_iff_isProjectiveMorphism k F.toSpec).2
    (Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.isProjectiveMorphism_of_isAmple F.toSpec
      (F.twist 1) ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).1 (F.ample_twist_one h)))

private lemma dim_eq_three {d : WithBot ℕ∞} (h : d + 1 = 4) : d = 3 := by
  have hb : d ≠ ⊥ := by rintro rfl; simpa using h
  lift d to ℕ∞ using hb with e
  have he : e + 1 = 4 := WithBot.coe_injective h
  have ht : e ≠ ⊤ := by rintro rfl; simp at he
  lift e to ℕ using ht with n
  have hn : n + 1 = 4 := ENat.coe_inj.mp he
  norm_num [show n = 3 by omega]

/-- Localizing at a weight-one coordinate introduces precisely one Laurent variable
over the coordinate ring of the corresponding projective open. -/
theorem model_dimension (F : SexticEquation k) (h : SexticAdmissible F) :
    topologicalKrullDim F.model = 3 := by
  let f := F.coordinate 0
  have hf : f ∈ F.grading 1 := F.coordinate_mem 0
  let B := HomogeneousLocalization.Away F.grading f
  letI := F.isProper_toSpec
  letI := F.coordinateRing_isDomain h
  letI := F.model_isIntegral h
  letI := finite_zeroPiece F
  letI : Algebra.FiniteType (F.grading 0) F.coordinateRing :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  letI : Algebra.FiniteType (F.grading 0) B := HomogeneousLocalization.Away.finiteType f 1 hf
  letI : Algebra k B := ((algebraMap (F.grading 0) B).comp (algebraMap k (F.grading 0))).toAlgebra
  letI : Algebra.FiniteType k B :=
    RingHom.FiniteType.comp
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType (F.grading 0) B))
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (F.grading 0)))
  letI : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (F.coordinate_zero_ne h))
  letI : IsDomain B := Function.Injective.isDomain (algebraMap B (Localization.Away f))
    (HomogeneousLocalization.val_injective _)
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  letI : Algebra.FiniteType k (Polynomial B) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  let p := (Polynomial.X : Polynomial B)
  have e := IsLocalization.algEquiv (Submonoid.powers p) (Localization.Away p) (LaurentPolynomial B)
  have hdim : ringKrullDim B + 1 = 4 := calc
    _ = ringKrullDim (Polynomial B) := Polynomial.ringKrullDim_of_isNoetherianRing.symm
    _ = ringKrullDim (Localization.Away p) :=
      (ringKrullDim_localization_away_eq k _ Polynomial.X_ne_zero).symm
    _ = ringKrullDim (LaurentPolynomial B) := e.toRingEquiv.ringKrullDim
    _ = ringKrullDim (Localization.Away f) :=
      (Stacks.GradedLocalization.awayLaurentEquiv F.grading hf).ringKrullDim
    _ = ringKrullDim F.coordinateRing := ringKrullDim_localization_away_eq k _ (F.coordinate_zero_ne h)
    _ = 4 := F.cone_dimension h
  let j := Proj.awayι F.grading f hf (by decide : 0 < 1)
  exact (topologicalKrullDim_eq_of_isOpen k F.model F.toSpec (Set.range j)
      j.isOpenEmbedding.isOpen_range (Set.range_nonempty _)).trans
    ((IsHomeomorph.topologicalKrullDim_eq _ j.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph).symm.trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim B).trans (dim_eq_three hdim)))

end
end FanoThreefolds.PanelB.DegreeOne.SexticEquation
