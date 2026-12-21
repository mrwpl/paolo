import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FanoThreefolds.PanelE.GenusSeven.Pentagon

variable {R : Type*} [CommRing R]

/-- The five scalar-Pfaffian residuals on the linear pentagon section. -/
def residual (s : R) (t : Fin 5 → R) : Fin 5 → R :=
  ![s * t 0 - t 1 * t 3, s * t 1 - t 2 * t 4, s * t 2 - t 3 * t 0,
    s * t 3 - t 4 * t 1, s * t 4 - t 0 * t 2]

def powers (x : R) : Fin 5 → R := ![x, x ^ 9, x ^ 4, x ^ 3, x ^ 5]

/-- Elimination in the affine chart is valid over arbitrary rings, including
nonreduced rings. The zeroth coordinate is the inverse parameter. -/
theorem solve (t : Fin 5 → R) (h : ∀ i, residual 1 t i = 0) :
    t = powers (t 0) ∧ t 0 ^ 12 = t 0 := by
  let x := t 0
  let z := t 3
  have h0 : x = t 1 * z := by simpa [residual, x, z, sub_eq_zero] using h 0
  have h1 : t 1 = t 2 * t 4 := by simpa [residual, sub_eq_zero] using h 1
  have h2 : t 2 = z * x := by simpa [residual, x, z, sub_eq_zero] using h 2
  have h3 : z = t 4 * t 1 := by simpa [residual, z, sub_eq_zero] using h 3
  have h4 : t 4 = x * t 2 := by simpa [residual, x, sub_eq_zero] using h 4
  have q4 : t 4 = x ^ 2 * z := by rw [h4, h2]; ring
  have q1 : t 1 = x ^ 3 * z ^ 2 := by rw [h1, h2, q4]; ring
  have hx : x = x ^ 3 * z ^ 3 := calc
    x = t 1 * z := h0
    _ = x ^ 3 * z ^ 3 := by rw [q1]; ring
  have hz : z = x ^ 3 := calc
    z = t 4 * t 1 := h3
    _ = x ^ 2 * (x ^ 3 * z ^ 3) := by rw [q4, q1]; ring
    _ = x ^ 2 * x := congrArg (fun a => x ^ 2 * a) hx.symm
    _ = x ^ 3 := by ring
  have q9 : t 1 = x ^ 9 := by rw [q1, hz]; ring
  have q24 : t 2 = x ^ 4 := by rw [h2, hz]; ring
  have q45 : t 4 = x ^ 5 := by rw [q4, hz]; ring
  constructor
  · funext i
    fin_cases i
    · rfl
    · exact q9
    · exact q24
    · exact hz
    · exact q45
  · change x ^ 12 = x
    calc
      x ^ 12 = x ^ 3 * (x ^ 3) ^ 3 := by ring
      _ = x ^ 3 * z ^ 3 := congrArg (fun a => x ^ 3 * a ^ 3) hz.symm
      _ = x := hx.symm

theorem residual_powers (x : R) (h : x ^ 12 = x) (i : Fin 5) :
    residual 1 (powers x) i = 0 := by
  have h14 : x ^ 14 = x ^ 3 := calc
    x ^ 14 = x ^ 12 * x ^ 2 := by ring
    _ = x * x ^ 2 := congrArg (fun a => a * x ^ 2) h
    _ = x ^ 3 := by ring
  fin_cases i <;> simp [residual, powers] <;> ring_nf <;> simp [h, h14]

/-- The bottom five Cartan equations on the same linear section. -/
def kernelResidual (t : Fin 5 → R) : Fin 5 → R :=
  ![t 0 * t 1 - t 4 ^ 2, t 1 * t 2 - t 0 ^ 2, t 2 * t 3 - t 1 ^ 2,
    t 3 * t 4 - t 2 ^ 2, t 4 * t 0 - t 3 ^ 2]

/-- In every homogeneous prime containing the slice, the vanishing of the
scalar forces all five remaining homogeneous coordinates to vanish. -/
theorem no_infinity [IsDomain R] (t : Fin 5 → R)
    (h : ∀ i, residual 0 t i = 0) (g : ∀ i, kernelResidual t i = 0) :
    t = 0 := by
  have p : t 1 * t 3 = 0 := by simpa [residual] using h 0
  have prev0 : t 0 = 0 → t 4 = 0 := by
    intro hz
    simpa [kernelResidual, hz] using g 0
  have prev1 : t 1 = 0 → t 0 = 0 := by
    intro hz
    simpa [kernelResidual, hz] using g 1
  have prev2 : t 2 = 0 → t 1 = 0 := by
    intro hz
    simpa [kernelResidual, hz] using g 2
  have prev3 : t 3 = 0 → t 2 = 0 := by
    intro hz
    simpa [kernelResidual, hz] using g 3
  have prev4 : t 4 = 0 → t 3 = 0 := by
    intro hz
    simpa [kernelResidual, hz] using g 4
  have z1 : t 1 = 0 := (mul_eq_zero.mp p).elim id (fun z => prev2 (prev3 z))
  have z0 := prev1 z1
  have z4 := prev0 z0
  have z3 := prev4 z4
  have z2 := prev3 z3
  funext i
  fin_cases i
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4

end FanoThreefolds.PanelE.GenusSeven.Pentagon
