import FanoThreefolds.LowGenusQuadricSplit
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Logic.Equiv.Option

open MvPolynomial

namespace FanoThreefolds.PanelE.QuadricFactorial

variable {k ι τ : Type*} [Field k]

noncomputable def diagonalPolynomial [Fintype ι] (w : ι → k) : MvPolynomial ι k :=
  ∑ i, C (w i) * X i ^ 2

theorem diagonalPolynomial_homogeneous [Fintype ι] (w : ι → k) :
    (diagonalPolynomial w).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X_pow (w i) i 2

@[simp] theorem eval_diagonalPolynomial [Fintype ι] (w : ι → k) (x : ι → k) :
    eval x (diagonalPolynomial w) = ∑ i, w i * (x i)^2 := by simp [diagonalPolynomial]

theorem quotient_factorial_transport {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (r : R) (s : S) (es : e r = s)
    (h : IsDomain (R ⧸ Ideal.span {r}) ∧ UniqueFactorizationMonoid (R ⧸ Ideal.span {r})) :
    IsDomain (S ⧸ Ideal.span {s}) ∧ UniqueFactorizationMonoid (S ⧸ Ideal.span {s}) := by
  let d := Ideal.quotientEquiv (Ideal.span {r}) (Ideal.span {s}) e (by
    rw [Ideal.map_span, Set.image_singleton]; exact congrArg (fun t => Ideal.span {t}) es.symm)
  letI := h.1
  exact ⟨MulEquiv.isDomain (R ⧸ Ideal.span {r}) d.symm.toMulEquiv,
    d.toMulEquiv.uniqueFactorizationMonoid h.2⟩

private theorem exists_two_weights [Fintype ι] (w : ι → k) (h : NoTwoProducts (diagonalPolynomial w)) :
    ∃ a b, a ≠ b ∧ w a ≠ 0 ∧ w b ≠ 0 := by
  classical
  by_cases zero : ∀ i, w i = 0
  · exact False.elim (h ⟨0, by simp [diagonalPolynomial, zero]⟩)
  obtain ⟨a, ha⟩ := not_forall.mp zero
  by_contra noPair
  have other (i) (hi : i ≠ a) : w i = 0 := by
    by_contra hn
    exact noPair ⟨a, i, hi.symm, ha, hn⟩
  have one : diagonalPolynomial w = C (w a) * X a ^ 2 := by
    unfold diagonalPolynomial
    exact Finset.sum_eq_single a (fun i _ hi => by simp [other i hi]) (by simp)
  let u : homogeneousSubmodule ι k 1 := ⟨C (w a) * X a, (isHomogeneous_X k a).C_mul _⟩
  let v : homogeneousSubmodule ι k 1 := ⟨X a, isHomogeneous_X k a⟩
  exact h ⟨![u, v, 0, 0], by simpa [u, v, pow_two, mul_assoc] using one⟩

private def onCoordinates (e : τ ≃ ι) : (ι → k) ≃ₗ[k] (τ → k) where
  toFun x i := x (e i)
  invFun y i := y (e.symm i)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def binarySubstitution (a r : k) :
    (Option (Option ι) → k) →ₗ[k] (Option (Option ι) → k) where
  toFun x
    | none => x none + r * x (some none)
    | some none => a * (x none - r * x (some none))
    | some (some i) => x (some (some i))
  map_add' x y := by
    funext i
    rcases i with _ | (_ | i) <;> simp [Pi.add_apply] <;> ring
  map_smul' c x := by
    funext i
    rcases i with _ | (_ | i) <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

private theorem binarySubstitution_injective [CharZero k] {a r : k} (ha : a ≠ 0) (hr : r ≠ 0) :
    Function.Injective (binarySubstitution (ι := ι) a r) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have s : x none + r * x (some none) = 0 := congrFun hx none
  have d : a * (x none - r * x (some none)) = 0 := congrFun hx (some none)
  have d' := (mul_eq_zero.mp d).resolve_left ha
  have twice : (2 : k) * x none = 0 := by linear_combination s + d'
  have z := (mul_eq_zero.mp twice).resolve_left (by norm_num)
  rw [z, zero_add] at s
  have z' := (mul_eq_zero.mp s).resolve_left hr
  funext i
  rcases i with _ | (_ | i)
  · exact z
  · exact z'
  · exact congrFun hx (some (some i))

private theorem binary_normal_form [Fintype ι] [IsAlgClosed k] [CharZero k]
    (w : Option (Option ι) → k) (ha : w none ≠ 0) (hb : w (some none) ≠ 0) :
    ∃ e : (Option (Option ι) → k) ≃ₗ[k] (Option (Option ι) → k),
      coordinateEquivalence e (hyperbolicPolynomial (diagonalPolynomial (w ∘ restIndex))) =
        diagonalPolynomial w := by
  classical
  let a := w none
  let b := w (some none)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-b / a) zero_lt_two
  have nr : r ≠ 0 := by
    intro z
    have hz : (0 : k) = -b / a := by simpa [z] using hr
    exact div_ne_zero (neg_ne_zero.mpr hb) ha hz.symm
  have product : r^2 * a = -b := (eq_div_iff ha).mp hr
  let L := binarySubstitution (ι := ι) a r
  have inj := binarySubstitution_injective (ι := ι) ha nr
  let e := LinearEquiv.ofBijective L ⟨inj, LinearMap.surjective_of_injective inj⟩
  refine ⟨e, MvPolynomial.funext fun x => ?_⟩
  simp only [coordinateEquivalence_apply, eval_coordinateSubstitution, hyperbolicPolynomial,
    map_add, map_mul, eval_X, eval_rename, eval_diagonalPolynomial, Fintype.sum_option]
  change (a * (x none - r * x (some none))) * (x none + r * x (some none)) +
      (∑ i : ι, w (restIndex i) * (x (restIndex i)) ^ 2) =
    a * x none ^ 2 + (b * x (some none) ^ 2 + ∑ i : ι, w (restIndex i) * x (restIndex i)^2)
  linear_combination -(x (some none))^2 * product

theorem diagonalPolynomial_factorial [Fintype ι] [IsAlgClosed k] [CharZero k]
    (w : ι → k) (high : NoTwoProducts (diagonalPolynomial w)) :
    IsDomain (MvPolynomial ι k ⧸ Ideal.span {diagonalPolynomial w}) ∧
    UniqueFactorizationMonoid (MvPolynomial ι k ⧸ Ideal.span {diagonalPolynomial w}) := by
  classical
  obtain ⟨a, b, ne, ha, hb⟩ := exists_two_weights w high
  let j : {i : ι // i ≠ a} := ⟨b, ne.symm⟩
  let J := {i : {i : ι // i ≠ a} // i ≠ j}
  let perm : Option (Option J) ≃ ι :=
    (Equiv.optionCongr (Equiv.optionSubtypeNe j)).trans (Equiv.optionSubtypeNe a)
  let v : Option (Option J) → k := w ∘ perm
  have h0 : v none ≠ 0 := by simpa [v, perm] using ha
  have h1 : v (some none) ≠ 0 := by simpa [v, perm, j] using hb
  let e := onCoordinates (k := k) perm
  have rearranged : coordinateEquivalence e (diagonalPolynomial v) = diagonalPolynomial w := by
    apply MvPolynomial.funext
    intro x
    simp only [coordinateEquivalence_apply, eval_coordinateSubstitution, eval_diagonalPolynomial]
    exact Equiv.sum_comp perm fun i => w i * x i^2
  have hv : NoTwoProducts (diagonalPolynomial v) := noTwoProducts_of_substitution e.toLinearMap _
    ((congrArg NoTwoProducts rearranged).mpr high)
  let q : homogeneousSubmodule J k 2 := ⟨diagonalPolynomial (v ∘ restIndex), diagonalPolynomial_homogeneous _⟩
  obtain ⟨changeOfBasis, form⟩ := binary_normal_form v h0 h1
  have hq : NoTwoProducts (hyperbolicPolynomial q.val) := noTwoProducts_of_substitution
    changeOfBasis.toLinearMap _ ((congrArg NoTwoProducts form).mpr hv)
  exact quotient_factorial_transport (coordinateEquivalence e).toRingEquiv _ _ rearranged
    (quotient_factorial_transport (coordinateEquivalence changeOfBasis).toRingEquiv _ _ form
      (hyperbolicPolynomial_factorial q hq))

end FanoThreefolds.PanelE.QuadricFactorial
