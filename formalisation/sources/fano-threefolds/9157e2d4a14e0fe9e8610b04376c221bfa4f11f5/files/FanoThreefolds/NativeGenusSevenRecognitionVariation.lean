import FanoThreefolds.NativeGenusBoundGenericDirections
import FanoThreefolds.NativeGenusBoundWedge

/-! Variation of a kernel on one principal open. The rows may be indexed
by an arbitrary type. Only the number of columns needs to be finite. -/

universe u v w t
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]
    {ι : Type w} {J : Type t} [Fintype J]

set_option maxHeartbeats 500000 in
private theorem rows_lift (A : ι → J → R) :
    ∃ d : R, d ≠ 0 ∧ ∀ ρ : R →ₐ[k] k, ρ d ≠ 0 →
      ∀ x : J → k, (∀ i, ∑ j, ρ (A i j) * x j = 0) →
      ∃ y : J → R, (∀ i, ∑ j, A i j * y j = 0) ∧ ∀ j, ρ (y j) = x j := by
  classical
  suffices h : ∀ s : Finset J, ∀ B : ι → J → R, (∀ i j, B i j ≠ 0 → j ∈ s) →
      ∃ d : R, d ≠ 0 ∧ ∀ ρ : R →ₐ[k] k, ρ d ≠ 0 →
        ∀ x : J → k, (∀ i, ∑ j, ρ (B i j) * x j = 0) →
        ∃ y : J → R, (∀ i, ∑ j, B i j * y j = 0) ∧ ∀ j, ρ (y j) = x j from
    h Finset.univ A fun _ _ _ => Finset.mem_univ _
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro B supp
    by_cases zero : ∀ i j, B i j = 0
    · refine ⟨1,one_ne_zero,fun ρ _ x _ =>
        ⟨fun j => algebraMap k R (x j),fun i => ?_,fun j => ρ.commutes (x j)⟩⟩
      simp [zero]
    push Not at zero
    obtain ⟨p,a,ha⟩ := zero
    let b := B p a
    let C (i : ι) (j : J) := b * B i j - B i a * B p j
    have sub (i j) (z : C i j ≠ 0) : j ∈ s.erase a := by
      apply Finset.mem_erase.mpr
      constructor
      · rintro rfl
        exact z (sub_eq_zero.mpr (mul_comm _ _))
      · by_contra out
        have dead (q) : B q j = 0 := Classical.byContradiction fun h => out (supp q j h)
        exact z (by simp [C,dead])
    obtain ⟨d,nd,liftRows⟩ := ih (s.erase a) (Finset.erase_ssubset (supp p a ha)) C sub
    refine ⟨d*b,mul_ne_zero nd ha,?_⟩
    intro ρ h x hx
    rw [map_mul] at h
    have nb : ρ b ≠ 0 := right_ne_zero_of_mul h
    let z (j) := x j / ρ b
    have shifted (i) : ∑ j, ρ (B i j) * z j = 0 := by
      rw [show (∑ j, ρ (B i j) * z j) = (∑ j, ρ (B i j) * x j) / ρ b by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm, hx,zero_div]
    have sol (i) : ∑ j, ρ (C i j) * z j = 0 := by
      simp only [C,map_sub,map_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
        ← Finset.mul_sum,shifted,mul_zero,sub_zero]
    obtain ⟨y,hy,sp⟩ := liftRows ρ (left_ne_zero_of_mul h) z sol
    let c := ∑ j, B p j * y j
    have van : ρ c = 0 := by
      simpa only [c,map_sum,map_mul,sp] using shifted p
    refine ⟨fun j => b*y j - if j = a then c else 0,?_,?_⟩
    · intro i
      have eq : b * (∑ j, B i j * y j) - B i a * c = 0 := by
        simpa only [C,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,c] using hy i
      simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,if_true]
      rw [show (∑ j, B i j * (b * y j)) = b * (∑ j, B i j * y j) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)]
      exact eq
    · intro j
      rw [map_sub,map_mul,sp]
      have zero : ρ (if j = a then c else 0) = 0 := by split <;> simp [van]
      rw [zero,sub_zero]
      exact mul_div_cancel₀ (x j) nb

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- At any point of the specified open each kernel vector has a variation
in every direction, satisfying the differentiated equations simultaneously. -/
theorem kernel_variation (A : ι → V →ₗ[k] R) :
    ∃ d : R, d ≠ 0 ∧ ∀ ρ : R →ₐ[k] k, ρ d ≠ 0 →
      ∀ x : V, (∀ i, ρ (A i x) = 0) → ∀ D : Derivation k R R,
        ∃ w : V, ∀ i, ρ (A i w) + ρ (D (A i x)) = 0 := by
  classical
  let e := Module.finBasis k V
  obtain ⟨d,nd,h⟩ := rows_lift (k := k) (fun i j => A i (e j))
  refine ⟨d,nd,?_⟩
  intro ρ nz x hx D
  have sum (i) : ∑ j, e.repr x j • A i (e j) = A i x := by
    simpa only [map_sum,map_smul] using congrArg (A i) (e.sum_repr x)
  have van (i) : ∑ j, ρ (A i (e j)) * e.repr x j = 0 := by
    have hh := (congrArg ρ (sum i)).trans (hx i)
    rw [map_sum] at hh
    simpa only [map_smul,smul_eq_mul,mul_comm] using hh
  obtain ⟨y,hy,sp⟩ := h ρ nz (fun j => e.repr x j) van
  refine ⟨∑ j, ρ (D (y j)) • e j,fun i => ?_⟩
  have diff : ρ (D (∑ j, A i (e j) * y j)) = ρ (D 0) :=
    congrArg (fun r => ρ (D r)) (hy i)
  simp only [map_zero,map_sum,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    sp,Finset.sum_add_distrib] at diff
  rw [← sum i]
  simpa only [map_sum,Derivation.map_smul,map_smul,smul_eq_mul,mul_comm] using diff

end FanoThreefolds.PanelE.GenusSevenRecognition
