import FanoThreefolds.NativeGenusSevenConstructionClifford
import FanoThreefolds.NativeGenusSevenConstructionPureRowCoordinates

namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
variable {R : Type*} [CommRing R]

private def detectingRow : Fin 5 → Fin 5 := ![4,4,4,4,3]
private def detectingSlot : Fin 5 → Fin 16 := ![11,8,6,5,5]

/-- With the scalar and two-form fixed, five linear components of Clifford
multiplication distinguish the four-form coordinates. The lower block of each
test row can be arbitrary. -/
private theorem four_slots_detect (L : Fin 5 → Fin 5 → R) (s : R) (b : Fin 10 → R)
    (y y' : Fin 5 → R) (values : ∀ i,
      let r := detectingRow i
      let w := Fin.append (fun j : Fin 5 => if r = j then (1 : R) else 0) (L r)
      clifford w (vector s b y) (detectingSlot i) = clifford w (vector s b y') (detectingSlot i)) :
    y = y' := by
  funext i
  have h := values i
  fin_cases i <;>
    simp [detectingRow,detectingSlot,clifford,vector,Fin.append,Fin.addCases] at h <;>
    exact h

theorem scalar_fourForm_ext (a : Fin 10 → R) (s : R) (b : Fin 10 → R) (y y' : Fin 5 → R)
    (same : ∀ r, clifford (graph (evenMask 0) a r) (vector s b y) =
      clifford (graph (evenMask 0) a r) (vector s b y')) : y = y' := by
  apply four_slots_detect (PanelB.Plucker.entries a) s b y y'
  intro i
  have h := congrFun (same (detectingRow i)) (detectingSlot i)
  rw [scalar_graph_row a (detectingRow i)] at h
  exact h

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
