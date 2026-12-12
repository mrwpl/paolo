import FanoThreefolds.APIGenusEightConstructionUnit01
import FanoThreefolds.APIGenusEightConstructionUnit48

namespace FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
open Frame
variable {R : Type*} [CommRing R]

theorem fifteen_eq_values (p : Fin 15 → R) : fifteen p = quadValues p := by
  funext i; fin_cases i <;> rfl

theorem points_quads (t : R) (i : Fin 15) : fifteen (points t) i = 0 := by
  rw [fifteen_eq_values]; exact pivot_quads _ i

theorem points_recover (p : Fin 15 → R) (h : p 0 = 1) (q : ∀ i, fifteen p i = 0) (s : ∀ i, cuts p i = 0) : points (recover p) = p ∧ equation (recover p) = 0 := by
  rw [fifteen_eq_values] at q; exact recover_tuple p h q s
end FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
