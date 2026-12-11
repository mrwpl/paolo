import FanoThreefolds.APIGenusEightConstructionUnit26

namespace FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Values of the fifteen quadrics on a tuple in a commutative ring. The
    identification with the oriented Pfaffians is made in Unit42. -/
def quadValues (p : Fin 15 → R) : Fin 15 → R :=
  let q (a b c d e f : Fin 15) := p a*p b-p c*p d+p e*p f
  ![q 0 9 1 6 2 5,q 0 10 1 7 3 5,q 0 11 1 8 4 5,
    q 0 12 2 7 3 6,q 0 13 2 8 4 6,q 0 14 3 8 4 7,
    q 1 12 2 10 3 9,q 1 13 2 11 4 9,q 1 14 3 11 4 10,
    q 2 14 3 13 4 12,q 5 12 6 10 7 9,q 5 13 6 11 8 9,
    q 5 14 7 11 8 10,q 6 14 7 13 8 12,q 9 14 10 13 11 12]

theorem pivot_quads (x : Fin 8 → R) (i : Fin 15) : quadValues (pivotMinors x) i = 0 := by
  fin_cases i <;> simp [quadValues,pivotMinors] <;> ring

def points (t : R) := pivotMinors (params (t^2) (t^3) (t^4 + (reciprocal t)^3))
def recover (p : Fin 15 → R) := p 2^2 * (p 4-p 2^2)
theorem points_base (t : R) : points t 0 = 1 := rfl

theorem points_cuts {t : R} (h : equation t = 0) (i : Fin 8) : cuts (points t) i = 0 := elimination_inv (constraints_param (mul_reciprocal t h) h) i

theorem recover_points {t : R} (h : equation t = 0) : recover (points t) = t := by
  have pow3 := congrArg (· ^ 3) (mul_reciprocal t h)
  change (t^2)^2*(t^4+(reciprocal t)^3-(t^2)^2)=t
  linear_combination t*pow3

theorem points_map (g : R →+* S) (t : R) (i : Fin 15) : g (points t i) = points (g t) i := by
  fin_cases i <;> simp [points,params,pivotMinors,reciprocal,map_ofNat]

theorem recover_map (g : R →+* S) (p : Fin 15 → R) : g (recover p) = recover (fun i => g (p i)) := by simp [recover]

theorem recover_tuple (p : Fin 15 → R) (h : p 0 = 1) (q : ∀ i, quadValues p i = 0) (s : ∀ i, cuts p i = 0) : points (recover p) = p ∧ equation (recover p) = 0 := by
  let x : Fin 8 → R := ![p 1,p 2,p 3,p 4,p 5,p 6,p 7,p 8]
  have q0 : p 0*p 9-p 1*p 6+p 2*p 5=0 := q 0
  have q1 : p 0*p 10-p 1*p 7+p 3*p 5=0 := q 1
  have q2 : p 0*p 11-p 1*p 8+p 4*p 5=0 := q 2
  have q3 : p 0*p 12-p 2*p 7+p 3*p 6=0 := q 3
  have q4 : p 0*p 13-p 2*p 8+p 4*p 6=0 := q 4
  have q5 : p 0*p 14-p 3*p 8+p 4*p 7=0 := q 5
  rw [h,one_mul] at q0 q1 q2 q3 q4 q5
  have piv : pivotMinors x = p := by
    funext i; fin_cases i <;> first | rfl | exact h.symm | (simp [pivotMinors,x]; first | linear_combination -q0 | linear_combination -q1 | linear_combination -q2 | linear_combination -q3 | linear_combination -q4 | linear_combination -q5)
  obtain ⟨hx,hs⟩ := elimination x (piv.symm ▸ s)
  let t := recover p
  let v := x 1*(x 3-x 1^2)
  obtain ⟨(hv : t*v=1),(hb : t^2=x 1),(hc : t^3=x 2),(hd : x 3=t^4+v^3),(hz : equation t=0)⟩ := constraints_recover hs
  have eqv : reciprocal t = v := by linear_combination v*(mul_reciprocal t hz) - reciprocal t*hv
  refine ⟨?_,hz⟩
  change pivotMinors (params (t^2) (t^3) (t^4+reciprocal t^3))=p
  rw [eqv,←hd,hb,hc,←hx,piv]

theorem tuple_at_infinity [IsDomain R] (p : Fin 15 → R) (a : p 0 = 0) (h : ∀ i, cuts p i = 0) (q : ∀ i, quadValues p i = 0) (i : Fin 15) : p i = 0 := by
  have sq (x : R) (h : x*x=0) : x=0 := (mul_eq_zero.mp h).elim id id
  have b : p 1=0 := h 0
  have c : p 2+p 5=0 := h 1
  have d : p 3+p 6=0 := h 2
  have e : p 4+p 7+p 9=0 := h 3
  have f : p 8+p 10=0 := h 4
  have g : p 11+p 12=0 := h 5
  have j : p 13-p 0=0 := h 6
  have m : p 14=0 := h 7
  have q0 : p 0*p 9-p 1*p 6+p 2*p 5=0 := q 0
  have q3 : p 0*p 12-p 2*p 7+p 3*p 6=0 := q 3
  have q5 : p 0*p 14-p 3*p 8+p 4*p 7=0 := q 5
  have q7 : p 1*p 13-p 2*p 11+p 4*p 9=0 := q 7
  have q10 : p 5*p 12-p 6*p 10+p 7*p 9=0 := q 10
  have q12 : p 5*p 14-p 7*p 11+p 8*p 10=0 := q 12
  have q14 : p 9*p 14-p 10*p 13+p 11*p 12=0 := q 14
  simp only [a,b,zero_mul,sub_zero,zero_add] at q0
  have c' := sq (p 2) (by linear_combination p 2*c - q0)
  have c'' : p 5=0 := by simpa [c'] using c
  simp only [a,c',zero_mul,sub_zero,zero_add] at q3
  have d' := sq (p 3) (by linear_combination p 3*d - q3)
  have d'' : p 6=0 := by simpa [d'] using d
  simp only [a,d',b,c',c'',d'',zero_mul,sub_zero,zero_add] at q5 q7 q10
  have e' := sq (p 4) (by linear_combination p 4*e-q5-q7)
  have e'' := sq (p 7) (by linear_combination p 7*e-q5-q10)
  have e''' : p 9=0 := by simpa [e',e''] using e
  simp only [c'',e'',zero_mul,sub_zero,zero_add] at q12
  have f' := sq (p 8) (by linear_combination p 8*f-q12)
  have f'' : p 10=0 := by simpa [f'] using f
  simp only [e''',f'',zero_mul,sub_zero,zero_add] at q14
  have g' := sq (p 11) (by linear_combination p 11*g-q14)
  have g'' : p 12=0 := by simpa [g'] using g
  have j' : p 13=0 := by simpa [a] using j
  fin_cases i <;> assumption
end FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
