import FanoThreefolds.NativeGenusNineConstructionSections
import FanoThreefolds.NativeGenusNineConstructionFrameIdeal

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE.GenusNine

theorem increasing_complete : ∀ a b c : Fin 6, a < b → b < c →
    ∃ i : Fin 20, Primitive.increasing i 0 = a ∧
      Primitive.increasing i 1 = b ∧ Primitive.increasing i 2 = c := by decide

variable {R : Type u} [CommRing R]

private theorem minor_swap_last (M : Matrix (Fin 3) (Fin 6) R) (a b c : Fin 6) :
    minorAt M a c b = -minorAt M a b c := by
  simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring

private theorem minor_swap_first (M : Matrix (Fin 3) (Fin 6) R) (a b c : Fin 6) :
    minorAt M b a c = -minorAt M a b c := by
  simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring

private theorem minor_swap_ends (M : Matrix (Fin 3) (Fin 6) R) (a b c : Fin 6) :
    minorAt M c b a = -minorAt M a b c := by
  simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring

private theorem minor_cycle (M : Matrix (Fin 3) (Fin 6) R) (a b c : Fin 6) :
    minorAt M b c a = minorAt M a b c := by
  simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring

/-- The comparison on the twenty alternating coordinates gives the signed
comparison on every ordered injection in the pinned Plücker embedding. -/
theorem ordered_minor (M : Matrix (Fin 3) (Fin 6) R) (q : Fin 14 → R)
    (h : Primitive.expand q = increasingMinors M) (v : Column) :
    signedValue q (orderedSlot (v 0) (v 1) (v 2)) = Grassmannian.plucker M v := by
  have sorted (a b c : Fin 6) (hab : a < b) (hbc : b < c) :
      signedValue q (increasingSlot a b c) = minorAt M a b c := by
    obtain ⟨i, h0, h1, h2⟩ := increasing_complete a b c hab hbc
    have hi := congrFun h i
    change signedValue q (orderedSlot (Primitive.increasing i 0) (Primitive.increasing i 1)
      (Primitive.increasing i 2)) =
      minorAt M (Primitive.increasing i 0) (Primitive.increasing i 1) (Primitive.increasing i 2) at hi
    simpa only [h0, h1, h2, orderedSlot, if_pos hab, if_pos hbc] using hi
  rw [← minorAt_column M v]
  let a := v 0
  let b := v 1
  let c := v 2
  have ab : a ≠ b := fun h => (by decide : (0 : Fin 3) ≠ 1) (v.injective h)
  have ac : a ≠ c := fun h => (by decide : (0 : Fin 3) ≠ 2) (v.injective h)
  have bc : b ≠ c := fun h => (by decide : (1 : Fin 3) ≠ 2) (v.injective h)
  change signedValue q (orderedSlot a b c) = minorAt M a b c
  by_cases hab : a < b
  · by_cases hbc : b < c
    · simpa only [orderedSlot, if_pos hab, if_pos hbc] using sorted a b c hab hbc
    · have hcb : c < b := lt_of_le_of_ne (le_of_not_gt hbc) bc.symm
      by_cases hac : a < c
      · rw [orderedSlot, if_pos hab, if_neg hbc, if_pos hac, signedValue_flip, sorted a c b hac hcb]
        exact (minor_swap_last M a c b).symm
      · have hca : c < a := lt_of_le_of_ne (le_of_not_gt hac) ac.symm
        rw [orderedSlot, if_pos hab, if_neg hbc, if_neg hac, sorted c a b hca hab]
        exact (minor_cycle M c a b).symm
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) ab.symm
    by_cases hac : a < c
    · rw [orderedSlot, if_neg hab, if_pos hac, signedValue_flip, sorted b a c hba hac]
      exact (minor_swap_first M b a c).symm
    · have hca : c < a := lt_of_le_of_ne (le_of_not_gt hac) ac.symm
      by_cases hbc : b < c
      · rw [orderedSlot, if_neg hab, if_neg hac, if_pos hbc, sorted b c a hbc hca]
        exact minor_cycle M a b c
      · have hcb : c < b := lt_of_le_of_ne (le_of_not_gt hbc) bc.symm
        rw [orderedSlot, if_neg hab, if_neg hac, if_neg hbc, signedValue_flip, sorted c b a hcb hba]
        exact (minor_swap_ends M c b a).symm

end FanoThreefolds.PanelE.GenusNine
