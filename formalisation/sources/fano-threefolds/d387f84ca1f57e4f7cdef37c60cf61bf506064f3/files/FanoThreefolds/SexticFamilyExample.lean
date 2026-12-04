import FanoThreefolds.SexticConstructionProof
import StacksFrontier.RingTheory.Smooth.AffineHypersurface
import StacksFrontier.RingTheory.GradedAlgebra.Proj.DegreeOneUnitAway
import StacksFrontier.AlgebraicGeometry.Descent.SmoothAlgebra
import StacksFrontier.RingTheory.HomogeneousLocalization.BaseAlgebra

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

universe u
namespace FanoThreefolds.PanelB.DegreeOne
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private def fermatPower : Fin 5 → ℕ := ![6, 6, 6, 3, 2]
private lemma fermatPower_pos (i : Fin 5) : 0 < fermatPower i := by fin_cases i <;> decide

def fermatSextic (k : Type u) [Field k] : SexticEquation k where
  polynomial := ∑ i : Fin 5, X i ^ fermatPower i
  homogeneous := IsWeightedHomogeneous.sum _ _ _ fun i _ => by
    have h : fermatPower i • sexticWeights i = 6 := by fin_cases i <;> decide
    exact h ▸ (isWeightedHomogeneous_X k sexticWeights i).pow (fermatPower i)

variable {k : Type u} [Field k]

private lemma fermat_coeff (j : Fin 5) :
    (fermatSextic k).polynomial.coeff (Finsupp.single j (fermatPower j)) = 1 := by
  classical
  change (∑ i : Fin 5, (X i : MvPolynomial (Fin 5) k) ^ fermatPower i).coeff _ = _
  rw [coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_X_pow]
  · intro i _ hij
    simp [coeff_X_pow, Finsupp.single_eq_single_iff, hij, (fermatPower_pos i).ne']
  · simp

private lemma fermat_derivative (j : Fin 5) : pderiv j (fermatSextic k).polynomial =
    C (fermatPower j : k) * X j ^ (fermatPower j - 1) := by
  classical
  change pderiv j (∑ i : Fin 5, X i ^ fermatPower i) = _
  rw [map_sum, Finset.sum_eq_single j]
  · simp [Derivation.leibniz_pow, pderiv_X]
  · intro i _ hij
    simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, hij, Ne.symm hij]
  · simp

private theorem smooth_fermat_cone [CharZero k] {g : (fermatSextic k).coordinateRing}
    (i : Fin 5) (hdiv : (fermatSextic k).coordinate i ∣ g) :
    Algebra.Smooth k (Localization.Away g) := by
  let F := fermatSextic k
  letI : Algebra.FinitePresentation k F.coordinateRing :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton F.polynomial)
  apply Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp
  intro q hq
  have hi : F.coordinate i ∉ q.asIdeal := fun hi => hq (q.asIdeal.mem_of_dvd hdiv hi)
  have hn : F.polynomial ≠ 0 := by
    intro hz
    have h := fermat_coeff (k := k) i
    change F.polynomial.coeff _ = 1 at h
    simp [hz] at h
  refine @Stacks.AffineHypersurface.isSmoothAt_of_pderiv_notMem k _ 5 F.polynomial hn
    q.asIdeal q.isPrime i ?_
  let π : MvPolynomial (Fin 5) k →+* F.coordinateRing := Ideal.Quotient.mk F.ideal.toIdeal
  intro h
  change π (pderiv i (fermatSextic k).polynomial) ∈ q.asIdeal at h
  rw [fermat_derivative, map_mul, map_pow] at h
  have hu : IsUnit (π (C (fermatPower i : k))) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (fermatPower_pos i).ne' :
      (fermatPower i : k) ≠ 0)).map (π.comp C)
  exact hi (q.isPrime.mem_of_pow_mem (fermatPower i - 1) ((q.asIdeal.unit_mul_mem_iff_mem hu).mp h))

private theorem smooth_fermat_chart [CharZero k] {g c b : (fermatSextic k).coordinateRing} {m : ℕ}
    (hc : c ∈ (fermatSextic k).grading (m+1)) (hb : b ∈ (fermatSextic k).grading m)
    (hcb : c*b = g) (i : Fin 5) (hdiv : (fermatSextic k).coordinate i ∣ g) :
    Smooth (Proj.awayι (fermatSextic k).grading g (Stacks.DegreeOneUnitAway.mul_mem hc hb hcb)
      (by omega) ≫ (fermatSextic k).toSpec) := by
  let F := fermatSextic k
  let B := Away F.grading g
  let φ := (fromZeroRingHom F.grading (.powers g)).comp (algebraMap k (F.grading 0))
  haveI : IsScalarTower k B (Localization.Away g) :=
    HomogeneousLocalization.isScalarTower_localization (.powers g)
  haveI : Module.FaithfullyFlat B (Localization.Away g) := Module.FaithfullyFlat.of_linearEquiv B
    (ℤ →₀ B) (Stacks.DegreeOneUnitAway.basisChartUnit hc hb hcb).repr
  letI := F.isProper_toSpec
  let j := Proj.awayι F.grading g (Stacks.DegreeOneUnitAway.mul_mem hc hb hcb) (by omega)
  have he : j ≫ F.toSpec = Spec.map (CommRingCat.ofHom φ) := by
    rw [SexticEquation.toSpec, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  have hfp : LocallyOfFinitePresentation (j ≫ F.toSpec) := inferInstance
  rw [he] at hfp
  haveI : Algebra.FinitePresentation k B := RingHom.finitePresentation_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).1 hfp)
  haveI := smooth_fermat_cone i hdiv
  change Smooth (j ≫ F.toSpec)
  rw [he]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.mpr
    (Stacks.RingTheory.SmoothDescent.smooth_of_faithfullyFlat_of_field (k := k) (A := B)
      (B := Localization.Away g)))

private lemma fermat_axis (x : (fermatSextic k).model) (i : Fin 5)
    (h : ∀ j, j ≠ i → (fermatSextic k).coordinate j ∈ x.asHomogeneousIdeal) :
    (fermatSextic k).coordinate i ∈ x.asHomogeneousIdeal := by
  classical
  let F := fermatSextic k
  let P := x.asHomogeneousIdeal.toIdeal
  have hsum : ∑ j : Fin 5, F.coordinate j ^ fermatPower j = 0 := by
    have hz : Ideal.Quotient.mk F.ideal.toIdeal F.polynomial = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F.polynomial)
    change Ideal.Quotient.mk F.ideal.toIdeal (∑ i : Fin 5, X i ^ fermatPower i) = 0 at hz
    simpa only [map_sum, map_pow] using hz
  have hall : ∑ j : Fin 5, F.coordinate j ^ fermatPower j ∈ P := hsum ▸ P.zero_mem
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hall
  apply x.isPrime.mem_of_pow_mem (fermatPower i)
  exact (P.add_mem_iff_left (P.sum_mem fun j hj => P.pow_mem_of_mem (h j (Finset.mem_erase.mp hj).1)
    _ (fermatPower_pos j))).mp hall

private theorem fermat_smooth (k : Type u) [Field k] [CharZero k] : Smooth (fermatSextic k).toSpec := by
  classical
  let F := fermatSextic k
  have charts (x : F.model) : ∃ U : F.model.Opens, x ∈ U ∧ Smooth (U.ι ≫ F.toSpec) := by
    suffices H : ∃ (i : Fin 5) (m : ℕ) (c b : F.coordinateRing), c ∈ F.grading (m+1) ∧
        b ∈ F.grading m ∧ c*b ∉ x.asHomogeneousIdeal ∧ F.coordinate i ∣ c*b by
      obtain ⟨i,m,c,b,hc,hb,hg,hi⟩ := H
      let j := Proj.awayι F.grading (c*b) (Stacks.DegreeOneUnitAway.mul_mem hc hb rfl) (by omega)
      refine ⟨j.opensRange, ?_, ?_⟩
      · rw [Proj.opensRange_awayι]; exact hg
      · haveI : Smooth (j ≫ F.toSpec) := smooth_fermat_chart hc hb rfl i hi
        rw [← j.isoOpensRange_inv_comp, Category.assoc]; infer_instance
    by_cases hn : ∃ i, sexticWeights i = 1 ∧ F.coordinate i ∉ x.asHomogeneousIdeal
    · obtain ⟨i,hw,hi⟩ := hn
      exact ⟨i,0,F.coordinate i,1,by simpa only [zero_add, ← hw] using F.coordinate_mem i,
        SetLike.one_mem_graded _,by simpa,by simp⟩
    push_neg at hn
    have lo (j : Fin 5) (h3 : j ≠ 3) (h4 : j ≠ 4) : F.coordinate j ∈ x.asHomogeneousIdeal :=
      hn j (by fin_cases j <;> first | rfl | contradiction)
    have both : ¬(F.coordinate 3 ∈ x.asHomogeneousIdeal ∧ F.coordinate 4 ∈ x.asHomogeneousIdeal) := by
      rintro ⟨h3,h4⟩
      obtain ⟨j,hj⟩ := F.exists_coordinate_notMem x
      by_cases h : j = 3; · exact hj (h ▸ h3)
      by_cases h' : j = 4; · exact hj (h' ▸ h4)
      exact hj (lo j h h')
    refine ⟨4,2,F.coordinate 4,F.coordinate 3,F.coordinate_mem 4,F.coordinate_mem 3,?_,dvd_mul_right ..⟩
    intro hh
    rcases x.isPrime.mem_or_mem hh with h4|h3
    · apply both ⟨?_,h4⟩
      exact fermat_axis x 3 fun j hj => by by_cases he : j = 4; exact he ▸ h4; exact lo j hj he
    · apply both ⟨h3,?_⟩
      exact fermat_axis x 4 fun j hj => by by_cases he : j = 3; exact he ▸ h3; exact lo j he hj
  letI := F.isProper_toSpec
  change Smooth F.toSpec
  apply (Scheme.Hom.smoothLocus_eq_top_iff (f := F.toSpec)).mp
  apply top_le_iff.mp
  intro x _
  obtain ⟨U, hx, hs⟩ := charts x
  have hmem : (⟨x, hx⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ F.toSpec.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    trivial
  exact hmem

theorem fermatSextic_admissible (k : Type u) [Field k] [CharZero k] :
    SexticAdmissible (fermatSextic k) :=
  ⟨(fermat_coeff (k := k) 3).trans_ne one_ne_zero, (fermat_coeff (k := k) 4).trans_ne one_ne_zero,
    fermat_smooth k⟩

theorem weightedSexticExampleStatement_proved : WeightedSexticExampleStatement.{u} := by
  intro k _ _ _
  let F := fermatSextic k
  have ha := fermatSextic_admissible k
  letI := F.model_isIntegral ha
  exact ⟨F, ha, inferInstance, suppliedWeightedSexticStatement_proved k F ha⟩

end
end FanoThreefolds.PanelB.DegreeOne
