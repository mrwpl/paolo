import RationalCurves.PolynomialAnnihilator
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Prime.Lemmas

/-! Degree-zero chart fractions and the global polynomial in the twisted
Euler sequence. Two distinct coordinate denominators suffice. In projective
dimension zero the Euler relation itself forces the only coefficient to vanish. -/

open MvPolynomial
namespace RationalCurves.Projective
noncomputable section

variable {I K F : Type*} [Field K] [Field F] {n e : ℕ}

theorem strip_coordinate {p : MvPolynomial I K} (i : I)
    (h : (X i ^ n * p).IsHomogeneous (n + e)) : p.IsHomogeneous e := by
  intro d hd
  have he : coeff (Finsupp.single i n + d) (X i ^ n * p) ≠ 0 := by
    rwa [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  have h' := h he
  simpa only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one,
    add_right_inj] using h'

variable (ρ : MvPolynomial I K →+* F) (hρ : Function.Injective ρ)
include hρ

theorem coordinate_nonzero (i : I) : ρ (X i) ≠ 0 :=
  fun h => X_ne_zero i (hρ (h.trans (map_zero ρ).symm))

theorem two_denominators {x : F} {i j : I} (hij : i ≠ j)
    (hi : ∃ m : ℕ, ∃ p : MvPolynomial I K,
      p.IsHomogeneous (m+e) ∧ ρ p = ρ (X i)^m * x)
    (hj : ∃ m : ℕ, ∃ p : MvPolynomial I K,
      p.IsHomogeneous (m+e) ∧ ρ p = ρ (X j)^m * x) :
    ∃ p : MvPolynomial I K, p.IsHomogeneous e ∧ ρ p = x := by
  obtain ⟨m,p,hp,ep⟩ := hi
  obtain ⟨l,q,_,eq⟩ := hj
  have he : X j ^ l * p = X i ^ m * q := by
    apply hρ
    rw [map_mul, map_mul, map_pow, map_pow, ep, eq, mul_left_comm]
  have hx : Prime (X i : MvPolynomial I K) := X_prime
  have hn : ¬ (X i : MvPolynomial I K) ∣ X j ^ l :=
    fun h => hij (X_dvd_X.mp (hx.dvd_of_dvd_pow h))
  obtain ⟨a,ha⟩ := hx.pow_dvd_of_dvd_mul_left m hn
    (show X i ^ m ∣ X j ^ l * p from ⟨q, he⟩)
  subst p
  rw [map_mul, map_pow] at ep
  exact ⟨a, strip_coordinate i hp, mul_left_cancel₀
    (pow_ne_zero _ (coordinate_nonzero ρ hρ i)) ep⟩

theorem polynomial_tuple [Fintype I] [Nonempty I] (b : I → F)
    (h : ∀ a i, ∃ m : ℕ, ∃ p : MvPolynomial I K,
      p.IsHomogeneous (m+e) ∧ ρ p = ρ (X i)^m * b a)
    (horizontal : ∑ a, ρ (X a) * b a = 0) :
    ∃ ω : EulerForm K I e, ∀ a, ρ (ω.coeff a) = b a := by
  classical
  have ha (a : I) : ∃ p : MvPolynomial I K, p.IsHomogeneous e ∧ ρ p = b a := by
    rcases subsingleton_or_nontrivial I with hs|hs
    · have hzero : ρ (X a) * b a = 0 := by
        rw [← horizontal]
        symm
        exact Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
          (fun b _ hba => False.elim (hba (Subsingleton.elim b a)))
      exact ⟨0, isHomogeneous_zero _ _ e, (map_zero ρ).trans
        ((mul_eq_zero.mp hzero).resolve_left (coordinate_nonzero ρ hρ a)).symm⟩
    obtain ⟨i,j,hij⟩ := exists_pair_ne I
    exact two_denominators ρ hρ hij (h a i) (h a j)
  choose p hp he using ha
  refine ⟨⟨p,hp,?_⟩, he⟩
  apply hρ
  simpa only [map_sum, map_mul, map_zero, he] using horizontal
end
end RationalCurves.Projective
