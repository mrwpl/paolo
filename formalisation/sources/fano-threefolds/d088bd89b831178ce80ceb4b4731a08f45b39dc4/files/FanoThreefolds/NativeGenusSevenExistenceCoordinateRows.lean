import FanoThreefolds.NativeGenusSevenExistenceModel
import FanoThreefolds.NativeGenusSevenConstructionSmoothFlag
import FanoThreefolds.ClaudeGenusEightExistenceUnit12

open AlgebraicGeometry MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (shorter simultaneous_shortening)

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

private def coordinateRows (k : Type u) [Field k] (a : Fin 16) : Form k :=
  ⟨X a, isHomogeneous_X k a⟩

private theorem coordinateRows_independent (k : Type u) [Field k] :
    LinearIndependent k (coordinateRows k) :=
  LinearIndependent.of_comp (polyGrading k 15 1).subtype (MvPolynomial.linearIndependent_X (Fin 16) k)

private theorem coordinateRows_regular (k : Type u) [Field k] :
    Flag.regularRows (coordinateRows k) := by
  intro t x vanish
  have pivot : Flag.evaluateRow t (coordinateRows k t) = 1 := by
    rw [Flag.evaluateRow_eq]
    change Flag.graphAlgebra (k := k) t (dehomCoeff k t (X t)) = 1
    rw [dehomCoeff_X_self, map_one]
  have bad : eval x (Flag.evaluateRow t (coordinateRows k t)) = 0 := vanish t
  rw [pivot, map_one] at bad
  exact (one_ne_zero bad).elim

private theorem shorten_to_seven {k : Type u} [Field k] [CharZero k] (d : ℕ) :
    ∀ L : Fin (d + 7) → Form k, LinearIndependent k L → Flag.regularRows L →
      ∃ T : Fin 7 → Form k, LinearIndependent k T ∧ Flag.regularRows T := by
  induction d with
  | zero => exact fun L lin full => ⟨L, lin, full⟩
  | succ d ih =>
    intro L lin full
    obtain ⟨a, reg⟩ := simultaneous_shortening (m := d + 7)
      (fun _ : Fin 16 => Flag.Vars.{u}) Flag.evaluateRow L full
    exact ih (shorter L a) (Claude20261209.GenusEight.shorter_independent L a lin) reg

/-- Seven independent original-field equations with full relative Jacobian rank
at every common zero on each actual half-spin chart. -/
theorem exists_regular_independent_spinor_rows (k : Type u) [Field k] [CharZero k] :
    ∃ L : Fin 7 → Form k, LinearIndependent k L ∧ Flag.regularRows L :=
  shorten_to_seven 9 (coordinateRows k) (coordinateRows_independent k) (coordinateRows_regular k)

end
end FanoThreefolds.PanelE.GenusSeven.Existence
