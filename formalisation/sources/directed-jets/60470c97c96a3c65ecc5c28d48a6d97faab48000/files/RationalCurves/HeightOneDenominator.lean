import MiyaokaMori.RingTheory.RegularLocalRing.LocalFactorialUnitCriterion

/-! The one-sided denominator criterion. Adapted from MiyaokaMori,
19bb10861c147ef393d002cdb03489130b653880, RingTheory/RegularLocalRing/
LocalFactorialUnitCriterion.lean (Apache-2.0). Require the denominator,
but not the numerator, to be outside each height-one prime. This gives
extension of arbitrary sections, including sections with zeros. -/

universe u v w
namespace RationalCurves.Hartogs
noncomputable section
set_option maxHeartbeats 700000

variable {A : Type u} [CommRing A] [IsDomain A] {K : Type w} [Field K]
  [Algebra A K] [IsFractionRing A K] (m : Ideal A) [m.IsPrime]
  (B : Type v) [CommRing B] [IsDomain B] [Algebra A B] [IsLocalization.AtPrime B m]
  [IsNoetherianRing B] [UniqueFactorizationMonoid B]

include m in
theorem clear {b a : B} (hba : IsRelPrime b a) (hb : b ≠ 0)
    (h : ∀ p : Ideal A, p.IsPrime → p.height = 1 →
      ∃ s t : A, s ∉ p ∧ algebraMap A B s * a = algebraMap A B t * b) :
    IsUnit b := by
  by_contra hnu
  obtain ⟨π,hπ,hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hb
  have hp : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  let q : Ideal B := Ideal.span {π}
  have hq : q.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h1 : q.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hπ.not_isUnit
  obtain ⟨s,t,hs,e⟩ := h (q.under A) (Ideal.IsPrime.under A q)
    ((IsLocalization.height_under m.primeCompl q).trans h1)
  have hπs : π ∣ algebraMap A B s * a := by rw [e]; exact Dvd.dvd.mul_left hd _
  rcases hp.dvd_or_dvd hπs with hps | hpa
  · exact hs (show algebraMap A B s ∈ q from Ideal.mem_span_singleton.mpr hps)
  · exact hπ.not_isUnit (hba hd hpa)

variable [Algebra B K] [IsScalarTower A B K]

include m in
theorem regular_fraction (f : K) (h : ∀ p : Ideal A, p.IsPrime → p.height = 1 →
    ∃ s t : A, s ∉ p ∧ algebraMap A K s * f = algebraMap A K t) :
    ∃ u : B, algebraMap B K u = f := by
  have : IsFractionRing B K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl B K
  have hi := IsFractionRing.injective B K
  obtain ⟨a,b,hb,hf⟩ := IsFractionRing.div_surjective (A := B) f
  have hb0 := nonZeroDivisors.ne_zero hb
  obtain ⟨v,u,c,hcop,hcb,hca⟩ := UniqueFactorizationMonoid.exists_reduced_factors b hb0 a
  have hc : c ≠ 0 := by rintro rfl; exact hb0 (by rw [← hcb,zero_mul])
  have hv : v ≠ 0 := by rintro rfl; exact hb0 (by rw [← hcb,mul_zero])
  have hck := (map_ne_zero_iff _ hi).mpr hc
  have hvk := (map_ne_zero_iff _ hi).mpr hv
  have he : f = algebraMap B K u / algebraMap B K v := by
    rw [← hf,← hca,← hcb,map_mul,map_mul,mul_div_mul_left _ _ hck]
  have hunit : IsUnit v := by
    apply clear m B hcop hv
    intro p hp h1
    obtain ⟨s,t,hs,ht⟩ := h p hp h1
    refine ⟨s,t,hs,hi ?_⟩
    rw [map_mul,map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    rw [he,mul_div_assoc',div_eq_iff hvk] at ht
    exact ht
  obtain ⟨w,hw⟩ := hunit.exists_left_inv
  refine ⟨u*w,?_⟩
  rw [he,eq_div_iff hvk,← map_mul,mul_assoc,hw,mul_one]

omit [IsFractionRing A K] in
theorem global (f : K) (h : ∀ p : Ideal A, p.IsPrime →
    ∃ s t : A, s ∉ p ∧ algebraMap A K s * f = algebraMap A K t) :
    ∃ t : A, algebraMap A K t = f := by
  let I : Ideal A := {
    carrier := {s | ∃ t : A, algebraMap A K s * f = algebraMap A K t}
    zero_mem' := ⟨0,by rw [map_zero,zero_mul]⟩
    add_mem' := by
      rintro a b ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x+y,by rw [map_add,add_mul,hx,hy,map_add]⟩
    smul_mem' := by
      rintro a b ⟨x,hx⟩
      exact ⟨a*x,by rw [smul_eq_mul,map_mul,mul_assoc,hx,map_mul]⟩ }
  have e : I = ⊤ := by
    by_contra hI
    obtain ⟨p,hp,le⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨s,t,hs,ht⟩ := h p hp.isPrime
    exact hs (le (show s ∈ I from ⟨t,ht⟩))
  have he : (1 : A) ∈ I := by rw [e]; trivial
  obtain ⟨t,h⟩ := he
  exact ⟨t,by rw [← h,map_one,one_mul]⟩

end
end RationalCurves.Hartogs
