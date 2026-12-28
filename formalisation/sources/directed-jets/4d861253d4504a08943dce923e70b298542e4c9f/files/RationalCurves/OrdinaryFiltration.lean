import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Lowest ordinary degree under nonlinear substitution

Version 13, lines 346–353. If each leading piece is linear and the
correction has order at least two, the product of the corrected powers
agrees with the product of the leading powers through its lowest degree.
-/

open MvPolynomial
open scoped Pointwise Classical
namespace RationalCurves
namespace Ordinary
variable {σ R ι : Type*} [CommRing R] {p q f g : MvPolynomial σ R} {a b : ℕ}

def AtLeast (a : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∀ d ∈ p.support, a ≤ d.degree

theorem AtLeast.vanish (h : AtLeast a p) (d : σ →₀ ℕ) (hd : d.degree < a) : coeff d p = 0 :=
  by_contra fun hn => hd.not_ge (h d (mem_support_iff.mpr hn))

theorem AtLeast.zero (a : ℕ) : AtLeast a (0 : MvPolynomial σ R) := by
  simp [AtLeast]

theorem AtLeast.add (hp : AtLeast a p) (hq : AtLeast a q) : AtLeast a (p + q) := by
  intro d hd
  exact (Finset.mem_union.mp (support_add hd)).elim (hp d) (hq d)

theorem AtLeast.mul (hp : AtLeast a p) (hq : AtLeast b q) : AtLeast (a+b) (p*q) := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add]
  exact Nat.add_le_add (hp _ hx) (hq _ hy)

theorem AtLeast.of_homogeneous (hp : p.IsHomogeneous a) : AtLeast a p := by
  intro d hd
  rw [Finsupp.degree_eq_weight_one]
  exact (hp (mem_support_iff.mp hd)).ge

/-- Both products have the specified order and differ only in higher degrees. -/
structure Leading (a : ℕ) (p f : MvPolynomial σ R) : Prop where
  left : AtLeast a p
  right : AtLeast a f
  error : AtLeast (a+1) (p-f)

theorem Leading.linear (hp : p.IsHomogeneous 1) (hq : AtLeast 2 q) :
    Leading 1 (p + q) p := by
  have h := AtLeast.of_homogeneous hp
  exact ⟨h.add fun d hd => le_trans (by decide : 1 ≤ 2) (hq d hd),
    h, by simpa using hq⟩

theorem Leading.one : Leading 0 (1 : MvPolynomial σ R) 1 :=
  ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, by rw [sub_self]; exact AtLeast.zero _⟩

theorem Leading.mul (hp : Leading a p f) (hq : Leading b q g) :
    Leading (a+b) (p*q) (f*g) := by
  refine ⟨hp.left.mul hq.left, hp.right.mul hq.right, ?_⟩
  rw [show p*q - f*g = (p-f)*q + f*(q-g) by rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact AtLeast.add (by simpa only [Nat.add_right_comm a 1 b] using hp.error.mul hq.left)
    (by simpa only [Nat.add_assoc] using hp.right.mul hq.error)

theorem Leading.pow (hp : Leading 1 p f) (n : ℕ) : Leading n (p^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Leading.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hp

theorem Leading.product (S : Finset ι) (e : ι → ℕ) (P F : ι → MvPolynomial σ R)
    (h : ∀ i, Leading 1 (P i) (F i)) :
    Leading (∑ i ∈ S, e i) (∏ i ∈ S, P i ^ e i) (∏ i ∈ S, F i ^ e i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty]; exact Leading.one
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ((h i).pow _).mul ih

theorem Leading.coeff_eq (hp : Leading a p f) (d : σ →₀ ℕ) (hd : d.degree ≤ a) :
    coeff d p = coeff d f := by
  rw [← sub_eq_zero, ← coeff_sub]
  exact hp.error.vanish d (Nat.lt_succ_of_le hd)

end Ordinary
end RationalCurves
