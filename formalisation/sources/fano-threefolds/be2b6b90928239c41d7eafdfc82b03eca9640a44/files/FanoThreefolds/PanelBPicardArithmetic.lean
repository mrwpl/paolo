import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.Cast.Lemmas

namespace FanoThreefolds.PanelB

/-- Two positive integral multiples of a primitive hyperplane cannot sum to one
hyperplane, as detected by its degree-five intersection functional. -/
theorem degreeFive_excludes_positive_split {P : Type*} [AddCommGroup P]
    (φ : P →+ ℤ) (h b m : P) (five : φ h = 5) (split : b + m = h)
    (pb : 0 < φ b) (pm : 0 < φ m) (v w : ℤ) (hv : v • h = b) (hw : w • h = m) : False := by
  have mult (r : ℤ) : φ (r • h) = r * 5 := calc
    φ (r • h) = r • φ h := map_zsmul φ r h
    _ = r * 5 := by rw [five, zsmul_eq_mul, Int.cast_id]
  have eb : φ b = v * 5 := (congrArg (fun x : P => φ x) hv.symm).trans (mult v)
  have em : φ m = w * 5 := (congrArg (fun x : P => φ x) hw.symm).trans (mult w)
  have total : φ b + φ m = 5 := (φ.map_add b m).symm.trans
    ((congrArg (fun x : P => φ x) split).trans five)
  omega

end FanoThreefolds.PanelB
