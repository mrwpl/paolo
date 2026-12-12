import FanoThreefolds.NativeGenusNineConstructionTransversal

universe u
namespace FanoThreefolds.PanelE.GenusNine.Adjacent
open Transversal

def mask (b : Bool) (i : Fin 3) : Bool := if i = 0 then b else false

variable {R : Type u} [CommRing R]

def display (b : Bool) (v : Fin 6 → R) : Matrix (Fin 3) (Fin 6) R :=
  if b then ![![-v 0,0,0,1,v 1,v 2],![-v 1,1,0,0,v 3,v 4],![-v 2,0,1,0,v 4,v 5]]
  else ![![1,0,0,v 0,v 1,v 2],![0,1,0,v 1,v 3,v 4],![0,0,1,v 2,v 4,v 5]]

theorem display_eq (b : Bool) (v : Fin 6 → R) : graph (mask b) v = display b v := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> rfl

end FanoThreefolds.PanelE.GenusNine.Adjacent
