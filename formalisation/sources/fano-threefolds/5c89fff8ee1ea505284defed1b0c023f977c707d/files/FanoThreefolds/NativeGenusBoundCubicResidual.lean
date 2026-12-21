import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A homogeneous elimination on the plane. The three overlapping
quadratic relations put the residual cubic in a three-dimensional space
of binary multiples of the first coordinate. -/

open MvPolynomial

universe u
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k]

private theorem coeff_shift (m : Fin 3 →₀ ℕ) (dm : m.degree = 3) (mc : m 2 = 0)
    (p : MvPolynomial (Fin 3) k) (d : Fin 3 →₀ ℕ) (dd : d.degree = 3) :
    (monomial m 1 * p).coeff (Finsupp.single 2 9 + d) =
      (C (p.coeff (Finsupp.single 2 9)) * monomial m 1).coeff d := by
  by_cases md : m = d
  · subst d
    rw [add_comm,coeff_monomial_mul,coeff_C_mul,coeff_monomial]
    simp
  · have off : ¬ m ≤ Finsupp.single 2 9 + d := by
      intro le
      have le' : m ≤ d := by
        intro i
        by_cases h : i = 2
        · rw [h,mc]
          exact Nat.zero_le _
        · simpa [Finsupp.single_apply,h,Ne.symm h] using le i
      obtain ⟨t,ht⟩ := exists_add_of_le le'
      rw [ht,map_add,dm] at dd
      have tz := (Finsupp.degree_eq_zero_iff t).mp (show t.degree = 0 by omega)
      exact md (by rw [ht,tz,add_zero])
    rw [coeff_monomial_mul',if_neg off,coeff_C_mul,coeff_monomial,if_neg md,mul_zero]

private theorem shifted_span (w p q r : MvPolynomial (Fin 3) k) (hw : w.IsHomogeneous 3)
    (x y z : Fin 3 →₀ ℕ) (hx : x.degree = 3) (hy : y.degree = 3) (hz : z.degree = 3)
    (cx : x 2 = 0) (cy : y 2 = 0) (cz : z 2 = 0)
    (eq : MvPolynomial.X 2 ^ 9 * w = monomial x 1 * p + monomial y 1 * q + monomial z 1 * r) :
    ∃ α β γ : k, w = C α * monomial x 1 + C β * monomial y 1 + C γ * monomial z 1 := by
  let b : Fin 3 →₀ ℕ := Finsupp.single 2 9
  refine ⟨p.coeff b,q.coeff b,r.coeff b,?_⟩
  have right := (((isHomogeneous_monomial (1 : k) hx).C_mul (p.coeff b)).add
    ((isHomogeneous_monomial (1 : k) hy).C_mul (q.coeff b))).add
      ((isHomogeneous_monomial (1 : k) hz).C_mul (r.coeff b))
  apply MvPolynomial.ext
  intro d
  by_cases hd : d.degree = 3
  · have h := congrArg (fun f : MvPolynomial (Fin 3) k => f.coeff (Finsupp.single 2 9 + d)) eq
    have cadd (i : Fin 3 →₀ ℕ) (f g : MvPolynomial (Fin 3) k) :
        (f + g).coeff i = f.coeff i + g.coeff i :=
      map_add (coeffAddMonoidHom i) f g
    rw [X_pow_eq_monomial,coeff_monomial_mul,one_mul,cadd,cadd,
      coeff_shift x hx cx p d hd,coeff_shift y hy cy q d hd,coeff_shift z hz cz r d hd] at h
    rw [cadd,cadd]
    exact h
  · exact (hw.coeff_eq_zero hd).trans (right.coeff_eq_zero hd).symm

private theorem three_steps {A : Type*} [CommRing A]
    (a b c w v u p q r t z : A)
    (h : c^3*w = a*b^2*p - a^2*b*q + a*c^2*v)
    (h' : c^3*v = a*b^2*r - a^2*b*t + a*c^2*u)
    (h'' : c^3*u = a*c^2*z - b*c^2*q) :
    c^9*w = a^3*(c^6*z) + a^2*b*(-2*c^6*q-a*c^5*t) + a*b^2*(c^6*p+a*c^5*r) := by
  linear_combination c^6*h + a*c^5*h' + a^2*c^4*h''

theorem residual_cubic (w v u p q r t z : MvPolynomial (Fin 3) k) (hw : w.IsHomogeneous 3) :
    let a : MvPolynomial (Fin 3) k := MvPolynomial.X 0
    let b : MvPolynomial (Fin 3) k := MvPolynomial.X 1
    let c : MvPolynomial (Fin 3) k := MvPolynomial.X 2
    c^3*w = a*b^2*p - a^2*b*q + a*c^2*v →
    c^3*v = a*b^2*r - a^2*b*t + a*c^2*u →
    c^3*u = a*c^2*z - b*c^2*q →
    ∃ α β γ : k, w = C α * a^3 + C β * (a^2*b) + C γ * (a*b^2) := by
  intro a b c h h' h''
  have eq := three_steps a b c w v u p q r t z h h' h''
  let x : Fin 3 →₀ ℕ := Finsupp.single 0 3
  let y : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let l : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have ax : a^3 = monomial x 1 := X_pow_eq_monomial
  have by' : a^2*b = monomial y 1 := by
    change a^2 * monomial (Finsupp.single 1 1) 1 = _
    rw [show a^2 = monomial (Finsupp.single 0 2) 1 from X_pow_eq_monomial,
      monomial_mul_monomial,one_mul]
  have bl : a*b^2 = monomial l 1 := by
    change monomial (Finsupp.single 0 1) 1 * b^2 = _
    rw [show b^2 = monomial (Finsupp.single 1 2) 1 from X_pow_eq_monomial,
      monomial_mul_monomial,one_mul]
  rw [ax,by',bl] at eq ⊢
  exact shifted_span w _ _ _ hw x y l (by simp [x]) (by simp [y]) (by simp [l])
    (by simp [x,Finsupp.single_apply]) (by simp [y,Finsupp.single_apply])
    (by simp [l,Finsupp.single_apply]) eq

end FanoThreefolds.PanelE.GenusBound.Products
