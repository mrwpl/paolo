import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A transverse slice used only to evaluate the ambient Plücker degree. -/
namespace FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
variable {R : Type*} [CommRing R]

def cuts (p : Fin 15 → R) : Fin 8 → R :=
  ![p 1,p 2+p 5,p 3+p 6,p 4+p 7+p 9,p 8+p 10,p 11+p 12,p 13-p 0,p 14]

def pivotMinors (x : Fin 8 → R) : Fin 15 → R :=
  ![1,x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 0*x 5-x 1*x 4,x 0*x 6-x 2*x 4,
    x 0*x 7-x 3*x 4,x 1*x 6-x 2*x 5,x 1*x 7-x 3*x 5,x 2*x 7-x 3*x 6]

def params (b c d : R) : Fin 8 → R := ![0,b,c,d,-b,-c,-d-b^2,-c*b]

def Constraints (b c d : R) : Prop := c^2=b^3 ∧ c*(d-b^2)=1 ∧ d^2+b^2*d-b^4=0

theorem elimination (x : Fin 8 → R) (h : ∀ i, cuts (pivotMinors x) i = 0) :
    x = params (x 1) (x 2) (x 3) ∧ Constraints (x 1) (x 2) (x 3) := by
  have a : x 0 = 0 := h 0
  have b : x 1 + x 4 = 0 := h 1
  have c : x 2 + x 5 = 0 := h 2
  have d : x 3 + x 6 + (x 0*x 5-x 1*x 4) = 0 := h 3
  have e : x 7 + (x 0*x 6-x 2*x 4) = 0 := h 4
  have b' : x 4 = -x 1 := by linear_combination b
  have c' : x 5 = -x 2 := by linear_combination c
  rw [a,b',zero_mul] at d e
  have d' : x 6 = -x 3 - (x 1)^2 := by linear_combination d
  have e' : x 7 = -x 2*x 1 := by linear_combination e
  have f : (x 0*x 7-x 3*x 4)+(x 1*x 6-x 2*x 5) = 0 := h 5
  have g : (x 1*x 7-x 3*x 5)-1 = 0 := h 6
  have j : x 2*x 7-x 3*x 6 = 0 := h 7
  rw [a,b',c',d',e'] at f; rw [e',c'] at g; rw [d',e'] at j
  have sq : x 2^2=x 1^3 := by linear_combination f
  refine ⟨?_,sq,?_,?_⟩
  · funext i; fin_cases i <;> first | rfl | exact a | exact b' | exact c' | exact d' | exact e'
  · linear_combination g
  · linear_combination j + x 1*sq

theorem elimination_inv {b c d : R} (h : Constraints b c d) (i : Fin 8) : cuts (pivotMinors (params b c d)) i = 0 := by
  obtain ⟨h1,h2,h3⟩ := h
  fin_cases i <;> simp [cuts,pivotMinors,params] <;> first | ring_nf <;> done | linear_combination h1 | linear_combination h2 | linear_combination h3 - b*h1

def equation (t : R) := t^14 + 3*t^7 + 1
def reciprocal (t : R) := -(t^13 + 3*t^6)

theorem mul_reciprocal (t : R) (h : equation t = 0) : t*reciprocal t = 1 := by
  unfold equation at h; unfold reciprocal; linear_combination -h

theorem constraints_param {t u : R} (hu : t*u=1) (h : equation t=0) : Constraints (t^2) (t^3) (t^4+u^3) := by
  have power (n : ℕ) : t^n*u^n=1 := by rw [←mul_pow,hu,one_pow]
  refine ⟨by ring,by linear_combination power 3,?_⟩
  unfold equation at h
  linear_combination u^6 * h - t^8 * (power 6) - 3*t^4*u^3*(power 3)

/-- The cusp parameter t=b²/c can be recovered without any division. -/
theorem constraints_recover {b c d : R} (hc : Constraints b c d) :
    let t := b^2*(d-b^2)
    let u := b*(d-b^2)
    t*u=1 ∧ t^2=b ∧ t^3=c ∧ d=t^4+u^3 ∧ equation t=0 := by
  intro t u
  obtain ⟨h1,h2,h3⟩ := hc
  let v := d-b^2
  have av : c*v=1 := h2
  have bv : b^3*v^2=1 := by rw [←h1,←mul_pow,av,one_pow]
  have inv : t*u=1 := by change b^2*v*(b*v)=1; linear_combination bv
  have hb : t^2=b := by change (b^2*v)^2=b; linear_combination b*bv
  have hcu : t^3=c := by rw [pow_succ,hb]; change b*(b^2*v)=c; linear_combination -v*h1 + c*av
  have uv : u^3=v := by change (b*v)^3=v; linear_combination v*bv
  have hd : d=t^4+u^3 := by rw [show t^4=(t^2)^2 by ring,hb,uv]; dsimp [v]; ring
  refine ⟨inv,hb,hcu,hd,?_⟩
  have h4 : (t^4+u^3)^2+(t^2)^2*(t^4+u^3)-(t^2)^4=0 := by rw [←hd,hb]; exact h3
  have p3 : t^3*u^3=1 := by rw [←mul_pow,inv,one_pow]
  unfold equation
  linear_combination t^6*h4 - (3*t^7+t^3*u^3+1)*p3
end FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
