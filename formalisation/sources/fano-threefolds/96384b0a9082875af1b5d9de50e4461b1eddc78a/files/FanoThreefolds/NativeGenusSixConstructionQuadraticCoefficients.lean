import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Degree.Support

open MvPolynomial

universe u

namespace FanoThreefolds.PanelE.GenusSix.Square

variable {k : Type u} [Field k] {n : ℕ}

noncomputable abbrev vertexScalar (F : homogeneousSubmodule (Fin (n+1)) k 2) : k :=
  F.val.coeff (Finsupp.single 0 2)

noncomputable def linearCoefficient (F : homogeneousSubmodule (Fin (n+1)) k 2) :
    homogeneousSubmodule (Fin n) k 1 :=
  ⟨(finSuccEquiv k n F.val).coeff 1,
    (show F.val.IsHomogeneous 2 from F.2).finSuccEquiv_coeff_isHomogeneous 1 1 rfl⟩

noncomputable def constantCoefficient (F : homogeneousSubmodule (Fin (n+1)) k 2) :
    homogeneousSubmodule (Fin n) k 2 :=
  ⟨(finSuccEquiv k n F.val).coeff 0,
    (show F.val.IsHomogeneous 2 from F.2).finSuccEquiv_coeff_isHomogeneous 0 2 rfl⟩

/-- The top coefficient when the vertex variable is separated is the constant
polynomial given by the actual coefficient of its square. -/
theorem top_coefficient (F : homogeneousSubmodule (Fin (n+1)) k 2) :
    (finSuccEquiv k n F.val).coeff 2 = C (vertexScalar F) := by
  let p := (finSuccEquiv k n F.val).coeff 2
  have h : p.IsHomogeneous 0 :=
    (show F.val.IsHomogeneous 2 from F.2).finSuccEquiv_coeff_isHomogeneous 2 0 rfl
  have constant : p = C (p.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h.totalDegree_le)
  have scalar : p.coeff 0 = vertexScalar F := by
    change ((finSuccEquiv k n F.val).coeff 2).coeff 0 = F.val.coeff (Finsupp.single 0 2)
    rw [finSuccEquiv_coeff_coeff, Finsupp.cons_zero_eq_single_zero]
  exact constant.trans (congrArg C scalar)

private theorem sum_three_descending {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ i ∈ Finset.range 3, f i) = f 2 + f 1 + f 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  calc
    f 0 + f 1 + f 2 = f 2 + (f 0 + f 1) := add_comm _ _
    _ = f 2 + (f 1 + f 0) := congrArg (fun a => f 2 + a) (add_comm (f 0) (f 1))
    _ = f 2 + f 1 + f 0 := (add_assoc _ _ _).symm

private theorem polynomial_expansion {R : Type*} [Semiring R] (p : Polynomial R)
    (bound : p.natDegree ≤ 2) (a : R) (lead : p.coeff 2 = a) :
    p = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
  calc
    p = ∑ i ∈ Finset.range 3, Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
      p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le bound)
    _ = _ := by rw [sum_three_descending, lead, pow_one, pow_zero, mul_one]

/-- The supplied homogeneous quadratic separates into a scalar, a degree-one
direction coefficient and a degree-two direction coefficient over k. -/
theorem quadratic_expansion (F : homogeneousSubmodule (Fin (n+1)) k 2) :
    finSuccEquiv k n F.val =
      Polynomial.C (C (vertexScalar F)) * Polynomial.X ^ 2 +
      Polynomial.C (linearCoefficient F).val * Polynomial.X +
      Polynomial.C (constantCoefficient F).val := by
  let p := finSuccEquiv k n F.val
  have bound : p.natDegree ≤ 2 :=
    ((natDegree_finSuccEquiv F.val).le.trans (degreeOf_le_totalDegree F.val 0)).trans
      (show F.val.IsHomogeneous 2 from F.2).totalDegree_le
  exact polynomial_expansion p bound (C (vertexScalar F)) (top_coefficient F)

theorem split_directions (P : MvPolynomial (Fin n) k) :
    finSuccEquiv k n (rename Fin.succ P) = Polynomial.C P := by
  have maps : (finSuccEquiv k n).toRingEquiv.toRingHom.comp (rename (R := k) Fin.succ).toRingHom =
      Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change finSuccEquiv k n (rename Fin.succ (C r)) = Polynomial.C (C r)
      rw [rename_C, finSuccEquiv_apply, eval₂Hom_C] <;> rfl
    · intro i
      change finSuccEquiv k n (rename Fin.succ (X i)) = Polynomial.C (X i)
      rw [rename_X, finSuccEquiv_X_succ]
  exact RingHom.congr_fun maps P

end FanoThreefolds.PanelE.GenusSix.Square
