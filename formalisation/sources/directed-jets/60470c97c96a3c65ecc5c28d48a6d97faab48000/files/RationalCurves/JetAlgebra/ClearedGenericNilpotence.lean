import RationalCurves.JetAlgebra.GenericNilpotence
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The manuscript's generic nilpotence, with denominators cleared.
A non-dense image of V(I)\V(J) is annihilated by a nonzero base function.
Its finite radial ideal then has a power contained in I after multiplying
by a nonzero base function. That function is a unit at the generic point.
The later sheaf argument must apply this to the actual affine jet ideals. -/

namespace RationalCurves.JetAlgebra
noncomputable section
variable {A R : Type*} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]

theorem base_function_of_nondense_image (I J : Ideal R)
    (h : closure (PrimeSpectrum.comap (algebraMap A R) ''
      (PrimeSpectrum.zeroLocus (I : Set R) \ PrimeSpectrum.zeroLocus (J : Set R))) ≠ Set.univ) :
    ∃ a : A, a ≠ 0 ∧ ∀ P : PrimeSpectrum R,
      P ∈ PrimeSpectrum.zeroLocus (I : Set R) \ PrimeSpectrum.zeroLocus (J : Set R) →
        algebraMap A R a ∈ P.asIdeal := by
  let S : Set (PrimeSpectrum A) := PrimeSpectrum.comap (algebraMap A R) ''
    (PrimeSpectrum.zeroLocus (I : Set R) \ PrimeSpectrum.zeroLocus (J : Set R))
  obtain ⟨L,hL⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (closure S)).mp isClosed_closure
  have hL0 : L ≠ ⊥ := by
    intro he
    apply h
    exact hL.trans (he ▸ PrimeSpectrum.zeroLocus_bot)
  obtain ⟨a,ha,ha0⟩ := L.ne_bot_iff.mp hL0
  refine ⟨a,ha0,fun P hP => ?_⟩
  have hm := subset_closure (Set.mem_image_of_mem (PrimeSpectrum.comap (algebraMap A R)) hP)
  rw [hL] at hm
  exact hm ha

theorem cleared_power_of_escaping_function (I J : Ideal R) (hJ : J.FG)
    (a : A) (ha : a ≠ 0)
    (hvan : ∀ P : PrimeSpectrum R,
      P ∈ PrimeSpectrum.zeroLocus (I : Set R) \ PrimeSpectrum.zeroLocus (J : Set R) →
        algebraMap A R a ∈ P.asIdeal) :
    ∃ c : A, c ≠ 0 ∧ ∃ M : ℕ, 0 < M ∧
      ∀ x ∈ J^M, algebraMap A R c * x ∈ I := by
  let L : Ideal R := Ideal.span {algebraMap A R a} * J
  have hrad : L ≤ I.radical := by
    apply (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff I L).mp
    intro P hP
    change P ∈ PrimeSpectrum.zeroLocus ((Ideal.span {algebraMap A R a} * J : Ideal R) : Set R)
    rw [PrimeSpectrum.zeroLocus_mul,PrimeSpectrum.zeroLocus_span]
    by_cases hPJ : P ∈ PrimeSpectrum.zeroLocus (J : Set R)
    · exact Or.inr hPJ
    · exact Or.inl (Set.singleton_subset_iff.mpr (hvan P ⟨hP,hPJ⟩))
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    ((Submodule.fg_span_singleton (algebraMap A R a)).mul hJ)
  let M := n+1
  have hM : L^M ≤ I := (Ideal.pow_le_pow_right n.le_succ).trans hn
  refine ⟨a^M,pow_ne_zero M ha,M,by omega,fun x hx => ?_⟩
  apply hM
  rw [map_pow]
  change (algebraMap A R a)^M * x ∈ (Ideal.span {algebraMap A R a} * J)^M
  rw [mul_pow,Ideal.span_singleton_pow]
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hx

theorem cleared_power_of_nondense_image (I J : Ideal R) (hJ : J.FG)
    (h : closure (PrimeSpectrum.comap (algebraMap A R) ''
      (PrimeSpectrum.zeroLocus (I : Set R) \ PrimeSpectrum.zeroLocus (J : Set R))) ≠ Set.univ) :
    ∃ c : A, c ≠ 0 ∧ ∃ M : ℕ, 0 < M ∧
      ∀ x ∈ J^M, algebraMap A R c * x ∈ I := by
  obtain ⟨a,ha,hvan⟩ := base_function_of_nondense_image I J h
  exact cleared_power_of_escaping_function I J hJ a ha hvan

theorem cleared_filtration_tail (I J : Ideal R) (c : R) (M p i : ℕ)
    (hc : ∀ x ∈ J^M, c*x ∈ I) (hi : M ≤ i) {x : R} (hx : x ∈ I^p * J^i) :
    c*x ∈ I^(p+1) := by
  refine Submodule.mul_induction_on (C := fun x => c*x ∈ I^(p+1)) hx ?_ ?_
  · intro r hr s hs
    have ht := Ideal.mul_mem_mul hr (hc s ((Ideal.pow_le_pow_right hi) hs))
    have he : I^p * I = I^(p+1) := (pow_succ I p).symm
    exact Eq.mpr (congrArg (fun y : R => y ∈ I^(p+1)) (mul_left_comm c r s))
      (he ▸ ht)
  · intro r s hr hs
    simpa only [mul_add] using Ideal.add_mem (I^(p+1)) hr hs

end
end RationalCurves.JetAlgebra
