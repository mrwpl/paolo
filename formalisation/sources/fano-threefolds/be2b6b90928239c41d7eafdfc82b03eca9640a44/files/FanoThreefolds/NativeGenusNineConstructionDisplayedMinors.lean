import FanoThreefolds.NativeGenusNineConstructionGraphDisplay
import FanoThreefolds.NativeGenusNineConstructionGraphValues

universe u
namespace FanoThreefolds.PanelE.GenusNine.Adjacent
open Transversal

variable {R : Type u} [CommRing R]

private def detEntries (a b c d e f g h i : R) : R :=
  a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

private theorem minorAt_entries (M : Matrix (Fin 3) (Fin 6) R) (a b c : Fin 6) :
    minorAt M a b c =
      detEntries (M 0 a) (M 0 b) (M 0 c) (M 1 a) (M 1 b) (M 1 c) (M 2 a) (M 2 b) (M 2 c) := by
  unfold minorAt
  rw [Matrix.det_fin_three]
  rfl

/-- The primitive coordinates of a symmetric graph are its entries, cofactors and determinant. -/
def bigCellValues (v : Fin 6 → R) : Fin 14 → R :=
  ![1, v 0, v 1, v 2, v 3, v 4, v 5,
    v 3 * v 5 - v 4^2, v 2 * v 4 - v 1 * v 5, v 1 * v 4 - v 2 * v 3,
    v 0 * v 5 - v 2^2, v 1 * v 2 - v 0 * v 4, v 0 * v 3 - v 1^2,
    v 0*v 3*v 5 + 2*v 1*v 2*v 4 - v 0*v 4^2 - v 3*v 2^2 - v 5*v 1^2]

theorem bigCell_coordinates (v : Fin 6 → R) :
    graphValues (mask false) v = bigCellValues v := by
  unfold graphValues
  rw [display_eq]
  funext i
  fin_cases i
  · change minorAt (display false v) 0 1 2 = 1
    rw [minorAt_entries]
    change detEntries 1 0 0 0 1 0 0 0 1 = 1
    unfold detEntries
    ring
  · change minorAt (display false v) 1 2 3 = v 0
    rw [minorAt_entries]
    change detEntries 0 0 (v 0) 1 0 (v 1) 0 1 (v 2) = v 0
    unfold detEntries
    ring
  · change -minorAt (display false v) 0 2 3 = v 1
    rw [minorAt_entries]
    change -detEntries 1 0 (v 0) 0 0 (v 1) 0 1 (v 2) = v 1
    unfold detEntries
    ring
  · change minorAt (display false v) 0 1 3 = v 2
    rw [minorAt_entries]
    change detEntries 1 0 (v 0) 0 1 (v 1) 0 0 (v 2) = v 2
    unfold detEntries
    ring
  · change -minorAt (display false v) 0 2 4 = v 3
    rw [minorAt_entries]
    change -detEntries 1 0 (v 1) 0 0 (v 3) 0 1 (v 4) = v 3
    unfold detEntries
    ring
  · change minorAt (display false v) 0 1 4 = v 4
    rw [minorAt_entries]
    change detEntries 1 0 (v 1) 0 1 (v 3) 0 0 (v 4) = v 4
    unfold detEntries
    ring
  · change minorAt (display false v) 0 1 5 = v 5
    rw [minorAt_entries]
    change detEntries 1 0 (v 2) 0 1 (v 4) 0 0 (v 5) = v 5
    unfold detEntries
    ring
  · change minorAt (display false v) 0 4 5 = v 3 * v 5 - v 4^2
    rw [minorAt_entries]
    change detEntries 1 (v 1) (v 2) 0 (v 3) (v 4) 0 (v 4) (v 5) = v 3 * v 5 - v 4^2
    unfold detEntries
    ring
  · change -minorAt (display false v) 0 3 5 = v 2 * v 4 - v 1 * v 5
    rw [minorAt_entries]
    change -detEntries 1 (v 0) (v 2) 0 (v 1) (v 4) 0 (v 2) (v 5) = v 2 * v 4 - v 1 * v 5
    unfold detEntries
    ring
  · change minorAt (display false v) 0 3 4 = v 1 * v 4 - v 2 * v 3
    rw [minorAt_entries]
    change detEntries 1 (v 0) (v 1) 0 (v 1) (v 3) 0 (v 2) (v 4) = v 1 * v 4 - v 2 * v 3
    unfold detEntries
    ring
  · change -minorAt (display false v) 1 3 5 = v 0 * v 5 - v 2^2
    rw [minorAt_entries]
    change -detEntries 0 (v 0) (v 2) 1 (v 1) (v 4) 0 (v 2) (v 5) = v 0 * v 5 - v 2^2
    unfold detEntries
    ring
  · change minorAt (display false v) 1 3 4 = v 1 * v 2 - v 0 * v 4
    rw [minorAt_entries]
    change detEntries 0 (v 0) (v 1) 1 (v 1) (v 3) 0 (v 2) (v 4) = v 1 * v 2 - v 0 * v 4
    unfold detEntries
    ring
  · change minorAt (display false v) 2 3 4 = v 0 * v 3 - v 1^2
    rw [minorAt_entries]
    change detEntries 0 (v 0) (v 1) 0 (v 1) (v 3) 1 (v 2) (v 4) = v 0 * v 3 - v 1^2
    unfold detEntries
    ring
  · change minorAt (display false v) 3 4 5 = v 0*v 3*v 5 + 2*v 1*v 2*v 4 - v 0*v 4^2 - v 3*v 2^2 - v 5*v 1^2
    rw [minorAt_entries]
    change detEntries (v 0) (v 1) (v 2) (v 1) (v 3) (v 4) (v 2) (v 4) (v 5) = v 0*v 3*v 5 + 2*v 1*v 2*v 4 - v 0*v 4^2 - v 3*v 2^2 - v 5*v 1^2
    unfold detEntries
    ring

/-- On the adjacent chart the six indicated primitive coordinates recover the graph entries. -/
theorem adjacent_readback (v : Fin 6 → R) :
    let p := graphValues (mask true) v
    ![-p 0, p 2, p 3, p 12, -p 11, p 10] = v := by
  dsimp only
  unfold graphValues
  rw [display_eq]
  funext i
  fin_cases i
  · change -minorAt (display true v) 0 1 2 = v 0
    rw [minorAt_entries]
    change -detEntries (-v 0) 0 0 (-v 1) 1 0 (-v 2) 0 1 = v 0
    unfold detEntries
    ring
  · change -minorAt (display true v) 0 2 3 = v 1
    rw [minorAt_entries]
    change -detEntries (-v 0) 0 1 (-v 1) 0 0 (-v 2) 1 0 = v 1
    unfold detEntries
    ring
  · change minorAt (display true v) 0 1 3 = v 2
    rw [minorAt_entries]
    change detEntries (-v 0) 0 1 (-v 1) 1 0 (-v 2) 0 0 = v 2
    unfold detEntries
    ring
  · change minorAt (display true v) 2 3 4 = v 3
    rw [minorAt_entries]
    change detEntries 0 1 (v 1) 0 0 (v 3) 1 0 (v 4) = v 3
    unfold detEntries
    ring
  · change -minorAt (display true v) 1 3 4 = v 4
    rw [minorAt_entries]
    change -detEntries 0 1 (v 1) 1 0 (v 3) 0 0 (v 4) = v 4
    unfold detEntries
    ring
  · change -minorAt (display true v) 1 3 5 = v 5
    rw [minorAt_entries]
    change -detEntries 0 1 (v 2) 1 0 (v 4) 0 0 (v 5) = v 5
    unfold detEntries
    ring

end FanoThreefolds.PanelE.GenusNine.Adjacent

