module

public import MMP.AlgebraicGeometry.MMP.BasepointFree.ProofData

open AlgebraicGeometry MMP.Mori Classical
public noncomputable section
universe u
namespace FanoThreefolds.PanelE

private theorem threshold_indexed_at {P A : Type*} [AddCommMonoid A] {l : ℕ}
    (F : Fin l → P) (inj : Function.Injective F) (w : Fin l → A) (j : Fin l) :
    (∑ i, Finsupp.single (F i) (w i)) (F j) = w j := by
  classical
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single j]
  · exact Finsupp.single_eq_same
  · intro i _ ne
    exact Finsupp.single_eq_of_ne (inj.ne ne).symm
  · simp

private theorem threshold_indexed_off {P A : Type*} [AddCommMonoid A] {l : ℕ}
    (F : Fin l → P) (w : Fin l → A) (p : P) (off : p ∉ Finset.univ.image F) :
    (∑ i, Finsupp.single (F i) (w i)) p = 0 := by
  classical
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact Finsupp.single_eq_of_ne fun eq => off (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, eq.symm⟩)

private theorem threshold_reduced_at {P : Type*} (V : Finset P) (x : P) :
    (∑ p ∈ V, Finsupp.single p (1 : ℤ)) x = if x ∈ V then 1 else 0 := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- For an average of two members, the new crepant coefficient is exactly
`-a_j + t r_j` at each adapted prime. Away from those primes it is `t/2`
on either residual support and zero elsewhere. -/
theorem threshold_two_member_coefficients {Y : Scheme.{u}} {l : ℕ}
    (F : Fin l → MMP.Mori.PrimeDivisor Y) (inj : Function.Injective F)
    (a : Fin l → ℚ) (r : Fin l → ℕ) (t : ℚ)
    (T U : Finset (MMP.Mori.PrimeDivisor Y)) (dT : Disjoint T (Finset.univ.image F))
    (dU : Disjoint U (T ∪ Finset.univ.image F)) :
    let R : Divisor Y := ∑ j, Finsupp.single (F j) (r j : ℤ)
    let D₁ : Divisor Y := (∑ E ∈ T, Finsupp.single E (1 : ℤ)) + R
    let D₂ : Divisor Y := (∑ E ∈ U, Finsupp.single E (1 : ℤ)) + R
    let B : QDivisor Y := -(∑ j, Finsupp.single (F j) (a j)) +
      (t / 2) • Divisor.toQDivisor (D₁ + D₂)
    (∀ j, B.coeff (F j) = -(a j) + t * (r j : ℚ)) ∧
    (∀ E, E ∉ Finset.univ.image F →
      B.coeff E = if E ∈ U ∪ T then t / 2 else 0) ∧
    B.support ⊆ U ∪ (T ∪ Finset.univ.image F) := by
  classical
  intro R D₁ D₂ B
  let S := Finset.univ.image F
  have general (E : MMP.Mori.PrimeDivisor Y) :
      B.coeff E = -(∑ j, Finsupp.single (F j) (a j)) E +
        (t / 2) * (((((if E ∈ T then 1 else 0) + R E) +
          ((if E ∈ U then 1 else 0) + R E)) : ℤ) : ℚ) := by
    simp only [B, D₁, D₂, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_neg,
      DivisorWithCoeffs.coeff_smul, smul_eq_mul, Divisor.coeff_toQDivisor]
    change -_ + _ * (((((∑ p ∈ T, Finsupp.single p (1 : ℤ)) E + R E) +
      ((∑ p ∈ U, Finsupp.single p (1 : ℤ)) E + R E)) : ℤ) : ℚ) = _
    rw [threshold_reduced_at T E, threshold_reduced_at U E, DivisorWithCoeffs.coeff_apply]
  have at_fixed (i : Fin l) : B.coeff (F i) = -(a i) + t * (r i : ℚ) := by
    have hS : F i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have ht : F i ∉ T := fun h => Finset.disjoint_left.mp dT h hS
    have hu : F i ∉ U := fun h => Finset.disjoint_left.mp dU h (Finset.mem_union_right _ hS)
    have hr : R (F i) = (r i : ℤ) := threshold_indexed_at F inj (fun j => (r j : ℤ)) i
    rw [general, threshold_indexed_at F inj, if_neg ht, if_neg hu, hr]
    push_cast
    ring
  have off (E : MMP.Mori.PrimeDivisor Y) (hE : E ∉ S) :
      B.coeff E = if E ∈ U ∪ T then t / 2 else 0 := by
    have hr : R E = 0 := threshold_indexed_off F (fun j => (r j : ℤ)) E hE
    rw [general, threshold_indexed_off F a E hE, hr]
    by_cases hu : E ∈ U
    · have ht : E ∉ T := fun h => Finset.disjoint_left.mp dU hu (Finset.mem_union_left _ h)
      simp [hu, ht]
    · by_cases ht : E ∈ T <;> simp [hu, ht]
  refine ⟨at_fixed, off, ?_⟩
  intro E hE
  by_contra h
  have noS : E ∉ S := fun he => h (Finset.mem_union_right _ (Finset.mem_union_right _ he))
  have noTU : E ∉ U ∪ T := fun he => h ((Finset.mem_union.mp he).elim
    (Finset.mem_union_left _) (fun ht => Finset.mem_union_right _ (Finset.mem_union_left _ ht)))
  exact (Finsupp.mem_support_iff.mp hE) ((off E noS).trans (if_neg noTU))

end FanoThreefolds.PanelE
