import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal

open MvPolynomial

namespace FanoThreefolds.PanelE.GenusSix.Coordinates

/-- If the pure vertex coefficient vanishes, every monomial of the homogeneous
form contains a direction variable. This holds for an arbitrary homogeneous
degree and an arbitrary number of directions. -/
theorem mem_direction_ideal_of_pure_coefficient_zero
    {k : Type*} [CommSemiring k] {n d : ℕ} (F : MvPolynomial (Fin (n + 1)) k)
    (homogeneous : F.IsHomogeneous d)
    (zero : F.coeff (Finsupp.single 0 d) = 0) :
    F ∈ Ideal.span ((X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k) ''
      Set.range (Fin.succ : Fin n → Fin (n + 1))) := by
  classical
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  by_contra missing
  have off (i : Fin n) : m i.succ = 0 := by
    by_contra h
    exact missing ⟨i.succ, ⟨i, rfl⟩, h⟩
  have pure : m = Finsupp.single 0 (m 0) := by
    apply Finsupp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Finsupp.single_eq_same.symm
    · simpa only [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)] using off j
  have deg : m.degree = d := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (homogeneous.coeff_eq_zero h)
  have pivot : m 0 = d :=
    ((congrArg (fun v : Fin (n + 1) →₀ ℕ => v.degree) pure).trans
      (Finsupp.degree_single 0 (m 0))).symm.trans deg
  have exponent : m = Finsupp.single 0 d := pure.trans (congrArg (Finsupp.single 0) pivot)
  apply MvPolynomial.mem_support_iff.mp hm
  rw [exponent]
  exact zero

end FanoThreefolds.PanelE.GenusSix.Coordinates
