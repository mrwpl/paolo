import Negativity.DegreeNormalIdealStability
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! The normal-domain algebra needed to eliminate embedded associated
primes of a nonzero principal ideal. -/

namespace Negativity

/-- Every associated prime of a nonzero principal quotient of a Noetherian
normal domain has height one. This is the local algebra input to the
height-one detection of Cartier transition units. -/
theorem normalDomain_associated_principal_height_one
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R]
    (b : R) (hb : b ≠ 0) (P : Ideal R)
    (hAssoc : IsAssociatedPrime P (R ⧸ Ideal.span {b})) :
    P.height = 1 := by
  let I : Ideal R := Ideal.span {b}
  obtain ⟨hprime, t, hP⟩ := (isAssociatedPrime_iff.mp hAssoc)
  haveI : P.IsPrime := hprime
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  have haI : a ∉ I := by
    intro ha
    have hz : (Ideal.Quotient.mk I a : R ⧸ I) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have hz' : (Ideal.Quotient.mk (Ideal.span {b}) a :
        R ⧸ Ideal.span {b}) = 0 := hz
    have htop : P = ⊤ := by
      rw [hP, hz', Submodule.colon_singleton_zero]
    exact hprime.ne_top htop
  have hbP : b ∈ P := by
    rw [hP, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change (Ideal.Quotient.mk I) (b * a) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact I.mul_mem_right a (Ideal.subset_span (Set.mem_singleton b))
  let K := FractionRing R
  let x : K := algebraMap R K a / algebraMap R K b
  let M := Submodule.map (Algebra.linearMap R K) P
  have hbn : algebraMap R K b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb
  have hxrep (q : R) (hq : q ∈ P) :
      ∃ l : R, x * algebraMap R K q = algebraMap R K l := by
    have hqann : q ∈ (⊥ : Submodule R (R ⧸ I)).colon
        {(Ideal.Quotient.mk I a : R ⧸ I)} := by rw [← hP]; exact hq
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hqann
    change (Ideal.Quotient.mk I) (q * a) = 0 at hqann
    have hqa : q * a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hqann
    obtain ⟨l, hl⟩ := Ideal.mem_span_singleton'.mp hqa
    refine ⟨l, ?_⟩
    dsimp [x]
    rw [div_mul_eq_mul_div, ← map_mul, mul_comm a q, ← hl,
      map_mul, mul_div_cancel_right₀ _ hbn]
  by_cases hstable : ∀ y ∈ M, x * y ∈ M
  · obtain ⟨r, hr⟩ := fraction_mem_of_stabilizes_nonzero_ideal
      P b hbP hb x hstable
    have hab : a = r * b := by
      apply IsFractionRing.injective R K
      have h : algebraMap R K r * algebraMap R K b =
          algebraMap R K a := by
        calc
          _ = x * algebraMap R K b := by rw [← hr]
          _ = algebraMap R K a := by
            dsimp [x]
            exact div_mul_cancel₀ _ hbn
      simpa only [map_mul] using h.symm
    exfalso
    exact haI (Ideal.mem_span_singleton'.mpr ⟨r, hab.symm⟩)
  · push Not at hstable
    obtain ⟨y, hy, hxy⟩ := hstable
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨k, hpk⟩ := hxrep p hp
    have hkP : k ∉ P := by
      intro hk
      apply hxy
      change x * algebraMap R K p ∈ M
      rw [hpk]
      exact ⟨k, hk, rfl⟩
    have hpmin : P ∈ (Ideal.span {p}).minimalPrimes := by
      refine ⟨⟨hprime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)⟩, ?_⟩
      intro Q hQ hQP
      intro q hq
      obtain ⟨l, hql⟩ := hxrep q hq
      have hmap : algebraMap R K (k * q) = algebraMap R K (p * l) := by
        calc
          algebraMap R K (k * q) = algebraMap R K k * algebraMap R K q := map_mul _ _ _
          _ = (x * algebraMap R K p) * algebraMap R K q := by rw [hpk]
          _ = (x * algebraMap R K q) * algebraMap R K p := by ring
          _ = algebraMap R K l * algebraMap R K p := by rw [hql]
          _ = algebraMap R K (p * l) := by rw [map_mul, mul_comm]
      have heq : k * q = p * l := IsFractionRing.injective R K hmap
      have hpQ : p ∈ Q := hQ.2 (Ideal.subset_span (Set.mem_singleton p))
      have hkq : k * q ∈ Q := by rw [heq]; exact Q.mul_mem_right l hpQ
      exact (hQ.1.mul_mem_iff_mem_or_mem.mp hkq).resolve_left
        (fun hkQ => hkP (hQP hkQ))
    have hle : P.height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
        (Ideal.span {p}) P hpmin
    have hne : P.height ≠ 0 := by
      intro hz
      have hbot : P = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp hz
      exact hb (by simpa [hbot] using hbP)
    exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)

end Negativity
