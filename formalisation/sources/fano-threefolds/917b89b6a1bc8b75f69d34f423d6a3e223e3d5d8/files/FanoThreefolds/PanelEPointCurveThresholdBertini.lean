module

public import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
import all MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC

open AlgebraicGeometry CategoryTheory MMP.Mori Classical

public noncomputable section

universe u v
namespace FanoThreefolds.PanelE

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsSmoothVariety k (Y ↘ Spec (.of k))]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
  {ι : Type v} [Fintype ι]

private theorem choose_residual_snc_member (M : Divisor Y) (hM : M.IsCartier)
    (t : ι → M.divisorialSubmodule ⊤)
    (ht : ∀ y : Y, ∃ (i : ι) (hi : t i ≠ 0), y ∉ (M.zeroDivisor (t i) hi).supp)
    (S : Finset (MMP.Mori.PrimeDivisor Y))
    (hS : DivisorWithCoeffs.IsSNC (Y ↘ Spec (.of k)) (∑ E ∈ S, Finsupp.single E (1 : ℤ))) :
    ∃ (c : ι → k)
      (hc : (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i) ≠ 0)
      (T : Finset (MMP.Mori.PrimeDivisor Y)),
      M.zeroDivisor _ hc = ∑ E ∈ T, Finsupp.single E (1 : ℤ) ∧ Disjoint T S ∧
      DivisorWithCoeffs.IsSNC (Y ↘ Spec (.of k))
        (∑ E ∈ T ∪ S, Finsupp.single E (1 : ℤ)) := by
  classical
  obtain ⟨Q, hQ, general⟩ := MMP.Mori.exists_polynomial_zeroDivisor_eq_sum_isSNC
    (k := k) M hM t ht S hS
  obtain ⟨i, hi, _⟩ := ht (Nonempty.some inferInstance)
  obtain ⟨P, hP, nonzero⟩ := MMP.Mori.exists_polynomial_sum_smul_ne_zero
    (k := k) (Y ↘ Spec (.of k)) t i hi
  obtain ⟨c, hc⟩ : ∃ c : ι → k, MvPolynomial.eval c (Q * P) ≠ 0 := by
    by_contra! vanishes
    exact mul_ne_zero hQ hP (MvPolynomial.funext fun a => by rw [vanishes a, map_zero])
  rw [map_mul] at hc
  have live := nonzero c (right_ne_zero_of_mul hc)
  obtain ⟨T, eqn, disj, snc, _⟩ := general c (left_ne_zero_of_mul hc) live
  exact ⟨c, live, T, eqn, disj, snc⟩

/-- Two actual coefficient vectors give reduced residual divisors with disjoint
prime components and simultaneous simple normal crossings with the fixed support. -/
theorem two_residual_snc_members (M : Divisor Y) (hM : M.IsCartier)
    (t : ι → M.divisorialSubmodule ⊤)
    (ht : ∀ y : Y, ∃ (i : ι) (hi : t i ≠ 0), y ∉ (M.zeroDivisor (t i) hi).supp)
    (S : Finset (MMP.Mori.PrimeDivisor Y))
    (hS : DivisorWithCoeffs.IsSNC (Y ↘ Spec (.of k)) (∑ E ∈ S, Finsupp.single E (1 : ℤ))) :
    ∃ (a b : ι → k)
      (ha : (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (a i) • t i) ≠ 0)
      (hb : (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (b i) • t i) ≠ 0)
      (T U : Finset (MMP.Mori.PrimeDivisor Y)),
      M.zeroDivisor _ ha = ∑ E ∈ T, Finsupp.single E (1 : ℤ) ∧
      M.zeroDivisor _ hb = ∑ E ∈ U, Finsupp.single E (1 : ℤ) ∧
      Disjoint T S ∧ Disjoint U (T ∪ S) ∧
      DivisorWithCoeffs.IsSNC (Y ↘ Spec (.of k))
        (∑ E ∈ U ∪ (T ∪ S), Finsupp.single E (1 : ℤ)) := by
  classical
  obtain ⟨a, ha, T, eqT, disT, sncT⟩ := choose_residual_snc_member M hM t ht S hS
  obtain ⟨b, hb, U, eqU, disU, sncU⟩ := choose_residual_snc_member M hM t ht (T ∪ S) sncT
  exact ⟨a, b, ha, hb, T, U, eqT, eqU, disT, disU, sncU⟩

end FanoThreefolds.PanelE
