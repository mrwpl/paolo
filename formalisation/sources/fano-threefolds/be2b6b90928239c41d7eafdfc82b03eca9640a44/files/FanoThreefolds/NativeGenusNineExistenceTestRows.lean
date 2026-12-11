import FanoThreefolds.NativeGenusNineConstructionTestForms
import FanoThreefolds.NativeGenusNineExistenceTarget
import FanoThreefolds.ClaudeGenusEightExistenceUnit12

open MvPolynomial
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full shorter simultaneous_shortening)
universe u v
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

/-- Each of the six equations has its own pivot among the fourteen primitive coordinates. -/
theorem rowForms_independent (k : Type u) [Field k] :
    LinearIndependent k (TestSlice.rowForms k) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let pivot : Fin 6 → Fin 14 := ![1, 4, 6, 7, 10, 12]
  have coefficient := congrArg (fun p : Form k => p.val.coeff (Finsupp.single (pivot i) 1)) hc
  fin_cases i <;> simpa (config := { decide := true })
    [Fin.sum_univ_succ, TestSlice.rowForms, pivot, MvPolynomial.coeff_X,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)] using coefficient

/-- A simultaneous original-field shortening preserves independence after a linear restriction
of the forms, as well as full Jacobian rank on each of a finite list of charts. -/
theorem shorten_projected_regular {k V W : Type u} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {m : ℕ} {ι : Type v} [Fintype ι] (σ : ι → Type u) [∀ t, Fintype (σ t)]
    (evalRow : ∀ t, V →ₗ[k] MvPolynomial (σ t) k) (restriction : V →ₗ[k] W)
    (L : Fin (m+1) → V) (regular : ∀ t, Full (evalRow t ∘ L))
    (independent : LinearIndependent k (restriction ∘ L)) :
    ∃ s : Fin m → k, (∀ t, Full (evalRow t ∘ shorter L s)) ∧
      LinearIndependent k (restriction ∘ shorter L s) := by
  obtain ⟨s, hs⟩ := simultaneous_shortening σ evalRow L regular
  refine ⟨s, hs, ?_⟩
  have natural : restriction ∘ shorter L s = shorter (restriction ∘ L) s := by
    funext i
    simp only [shorter, Function.comp_apply, map_sub, map_smul]
  rw [natural]
  exact Claude20261209.GenusEight.shorter_independent _ _ independent

end
end FanoThreefolds.PanelE.GenusNine.Existence
