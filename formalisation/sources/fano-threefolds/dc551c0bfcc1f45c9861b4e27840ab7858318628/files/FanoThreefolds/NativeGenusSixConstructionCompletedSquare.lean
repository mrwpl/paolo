import FanoThreefolds.NativeGenusSixConstructionQuadraticCoefficients
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

open MvPolynomial

universe u

namespace FanoThreefolds.PanelE.GenusSix.Square

variable {k : Type u} [Field k] {n : ℕ}

noncomputable def translationForm (F : homogeneousSubmodule (Fin (n+1)) k 2) :
    homogeneousSubmodule (Fin n) k 1 :=
  ⟨C ((2 * vertexScalar F)⁻¹) * (linearCoefficient F).val,
    (show (linearCoefficient F).val.IsHomogeneous 1 from (linearCoefficient F).property).C_mul _⟩

noncomputable def branchForm (F : homogeneousSubmodule (Fin (n+1)) k 2) :
    homogeneousSubmodule (Fin n) k 2 :=
  ⟨(translationForm F).val ^ 2 - C ((vertexScalar F)⁻¹) * (constantCoefficient F).val,
    ((show (translationForm F).val.IsHomogeneous 1 from (translationForm F).property).pow 2).sub
      ((show (constantCoefficient F).val.IsHomogeneous 2 from (constantCoefficient F).property).C_mul _)⟩

/-- Translate the vertex coordinate by a homogeneous linear form. -/
noncomputable def changeOfVertex (F : homogeneousSubmodule (Fin (n+1)) k 2) :
    MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  (finSuccEquiv k n).trans ((Polynomial.algEquivAevalXAddC (-(translationForm F).val)).restrictScalars k)

private theorem translate_X {A : Type*} [CommRing A] (t : A) :
    Polynomial.algEquivAevalXAddC (-t) Polynomial.X = Polynomial.X - Polynomial.C t := by
  change Polynomial.aeval (Polynomial.X + Polynomial.C (-t)) Polynomial.X = _
  rw [Polynomial.aeval_X, map_neg, sub_eq_add_neg]

theorem changeOfVertex_X (F : homogeneousSubmodule (Fin (n+1)) k 2) :
    changeOfVertex F (X 0) = Polynomial.X - Polynomial.C (translationForm F).val := by
  change Polynomial.algEquivAevalXAddC (-(translationForm F).val) (finSuccEquiv k n (X 0)) = _
  rw [finSuccEquiv_X_zero, translate_X]

theorem changeOfVertex_directions (F : homogeneousSubmodule (Fin (n+1)) k 2)
    (P : MvPolynomial (Fin n) k) :
    changeOfVertex F (rename Fin.succ P) = Polynomial.C P := by
  let t := Polynomial.algEquivAevalXAddC (-(translationForm F).val)
  change t (finSuccEquiv k n (rename Fin.succ P)) = _
  rw [split_directions]
  exact t.commutes P

/-- Express the translation in the original standard graded polynomial ring. -/
noncomputable def linearChange (F : homogeneousSubmodule (Fin (n+1)) k 2) :=
  (changeOfVertex F).trans (finSuccEquiv k n).symm

theorem linearChange_vertex (F : homogeneousSubmodule (Fin (n+1)) k 2) :
    linearChange F (X 0) = X 0 - rename Fin.succ (translationForm F).val := by
  apply (finSuccEquiv k n).injective
  change (finSuccEquiv k n) ((finSuccEquiv k n).symm (changeOfVertex F (X 0))) = _
  rw [AlgEquiv.apply_symm_apply, changeOfVertex_X, map_sub, finSuccEquiv_X_zero, split_directions]

theorem linearChange_directions (F : homogeneousSubmodule (Fin (n+1)) k 2)
    (P : MvPolynomial (Fin n) k) :
    linearChange F (rename Fin.succ P) = rename Fin.succ P := by
  apply (finSuccEquiv k n).injective
  change (finSuccEquiv k n) ((finSuccEquiv k n).symm (changeOfVertex F (rename Fin.succ P))) = _
  rw [AlgEquiv.apply_symm_apply, changeOfVertex_directions, split_directions]

private theorem homogeneous_of_linear_variables
    (e : MvPolynomial (Fin (n+1)) k ≃ₐ[k] MvPolynomial (Fin (n+1)) k)
    (linearImages : ∀ i, (e (X i)).IsHomogeneous 1) {d : ℕ} {P : MvPolynomial (Fin (n+1)) k}
    (homogeneous : P.IsHomogeneous d) : (e P).IsHomogeneous d := by
  have maps : aeval (fun i => e (X i)) = e.toAlgHom :=
    MvPolynomial.algHom_ext (fun i => aeval_X _ _)
  have h := homogeneous.aeval (fun i => e (X i)) linearImages
  rw [maps, one_mul] at h
  exact h

/-- Both directions of the automorphism preserve each homogeneous component. -/
theorem linearChange_homogeneous_iff (F : homogeneousSubmodule (Fin (n+1)) k 2)
    (P : MvPolynomial (Fin (n+1)) k) (d : ℕ) :
    (linearChange F P).IsHomogeneous d ↔ P.IsHomogeneous d := by
  let e := linearChange F
  let b := rename Fin.succ (translationForm F).val
  have bh : b.IsHomogeneous 1 :=
    (show (translationForm F).val.IsHomogeneous 1 from (translationForm F).property).rename_isHomogeneous
  have keep (i : Fin n) : e (X i.succ) = X i.succ := by
    simpa only [rename_X] using linearChange_directions F (X i)
  have first : e (X 0) = X 0 - b := linearChange_vertex F
  have firstInv : e.symm (X 0) = X 0 + b := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, map_add, first, show e b = b from linearChange_directions F _,
      sub_add_cancel]
  have keepInv (i : Fin n) : e.symm (X i.succ) = X i.succ :=
    e.symm_apply_eq.mpr (keep i).symm
  constructor
  · intro h
    have ih (i : Fin (n+1)) : (e.symm (X i)).IsHomogeneous 1 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [firstInv]
        exact (isHomogeneous_X k 0).add bh
      · rw [keepInv]
        exact isHomogeneous_X k j.succ
    have eh : (e P).IsHomogeneous d := h
    simpa only [AlgEquiv.symm_apply_apply] using homogeneous_of_linear_variables e.symm ih eh
  · intro h
    refine homogeneous_of_linear_variables e ?_ h
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [first]
      exact (isHomogeneous_X k 0).sub bh
    · rw [keep]
      exact isHomogeneous_X k j.succ

private theorem square_identity {A : Type*} [CommRing A] (a b h d q T : A)
    (linear : 2 * a * h = b) (constant : a * (h ^ 2 - q) = d) :
    a * (T - h) ^ 2 + b * (T - h) + d = a * (T ^ 2 - q) := by
  rw [← linear, ← constant]
  ring

variable [CharZero k]

private theorem coefficient_identities (F : homogeneousSubmodule (Fin (n+1)) k 2)
    (hc : vertexScalar F ≠ 0) :
    2 * C (vertexScalar F) * (translationForm F).val = (linearCoefficient F).val ∧
      C (vertexScalar F) * ((translationForm F).val ^ 2 - (branchForm F).val) =
        (constantCoefficient F).val := by
  let c := vertexScalar F
  let A := MvPolynomial (Fin n) k
  have double : (2 : A) * C c * C ((2 * c)⁻¹) = 1 := by
    have h : (2 * c) * (2 * c)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hc)
    simpa only [map_mul, map_ofNat, map_one] using congrArg (C : k →+* A) h
  have inverse : (C c : A) * C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  constructor
  · change 2 * C c * (C ((2 * c)⁻¹) * (linearCoefficient F).val) = _
    rw [← mul_assoc, double, one_mul]
  · change C c * ((translationForm F).val ^ 2 - ((translationForm F).val ^ 2 -
      C c⁻¹ * (constantCoefficient F).val)) = _
    rw [sub_sub_cancel, ← mul_assoc, inverse, one_mul]

/-- The given quadratic becomes a unit times the monic equation T²−q, with
q an actual quadratic in the direction coordinates over the same field. -/
theorem changeOfVertex_quadratic (F : homogeneousSubmodule (Fin (n+1)) k 2)
    (hc : vertexScalar F ≠ 0) :
    changeOfVertex F F.val = Polynomial.C (C (vertexScalar F)) *
      (Polynomial.X ^ 2 - Polynomial.C (branchForm F).val) := by
  let A := MvPolynomial (Fin n) k
  let t := Polynomial.algEquivAevalXAddC (-(translationForm F).val)
  have fixed (r : A) : t (Polynomial.C r) = Polynomial.C r := t.commutes r
  have shifted : t Polynomial.X = Polynomial.X - Polynomial.C (translationForm F).val :=
    translate_X _
  obtain ⟨linear, constant⟩ := coefficient_identities F hc
  change t (finSuccEquiv k n F.val) = _
  rw [quadratic_expansion]
  simp only [map_add, map_mul, map_pow, fixed, shifted]
  apply square_identity
  · simpa only [map_mul, map_ofNat] using congrArg (Polynomial.C : A →+* Polynomial A) linear
  · simpa only [map_mul, map_sub, map_pow] using congrArg (Polynomial.C : A →+* Polynomial A) constant

/-- The same equation in the standard grading on the original variables. -/
theorem linearChange_quadratic (F : homogeneousSubmodule (Fin (n+1)) k 2)
    (hc : vertexScalar F ≠ 0) :
    linearChange F F.val = C (vertexScalar F) * (X 0 ^ 2 - rename Fin.succ (branchForm F).val) := by
  apply (finSuccEquiv k n).injective
  have coeff (a : k) : finSuccEquiv k n (C a) = Polynomial.C (C a) := by
    simpa only [rename_C] using split_directions (n := n) (C a)
  change finSuccEquiv k n ((finSuccEquiv k n).symm (changeOfVertex F F.val)) = _
  simp only [AlgEquiv.apply_symm_apply, changeOfVertex_quadratic F hc, map_mul, map_sub, map_pow,
    coeff, finSuccEquiv_X_zero, split_directions]

/-- The same change takes every prescribed direction ideal along unchanged.
In particular it allows the pulled-back Plücker equations in the same quotient. -/
theorem changeOfVertex_ideal (F : homogeneousSubmodule (Fin (n+1)) k 2)
    (hc : vertexScalar F ≠ 0) (J : Ideal (MvPolynomial (Fin n) k)) :
    (J.map (rename (R := k) Fin.succ).toRingHom ⊔ Ideal.span {F.val}).map
        (changeOfVertex F).toRingEquiv.toRingHom =
      J.map Polynomial.C ⊔ Ideal.span {Polynomial.X ^ 2 - Polynomial.C (branchForm F).val} := by
  let e := changeOfVertex F
  have fixed : e.toRingEquiv.toRingHom.comp (rename (R := k) Fin.succ).toRingHom = Polynomial.C :=
    RingHom.ext (changeOfVertex_directions F)
  rw [Ideal.map_sup, Ideal.map_map, fixed, Ideal.map_span, Set.image_singleton]
  congr 1
  change Ideal.span {e F.val} = _
  rw [show e F.val = _ from changeOfVertex_quadratic F hc]
  apply Ideal.span_singleton_mul_left_unit
  exact ((isUnit_iff_ne_zero.mpr hc).map (C : k →+* MvPolynomial (Fin n) k)).map Polynomial.C

noncomputable def quotientChangeOfVertex (F : homogeneousSubmodule (Fin (n+1)) k 2)
    (hc : vertexScalar F ≠ 0) (J : Ideal (MvPolynomial (Fin n) k)) :
    (MvPolynomial (Fin (n+1)) k ⧸ (J.map (rename (R := k) Fin.succ).toRingHom ⊔ Ideal.span {F.val})) ≃ₐ[k]
      Polynomial (MvPolynomial (Fin n) k) ⧸
        (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X ^ 2 - Polynomial.C (branchForm F).val}) :=
  Ideal.quotientEquivAlg _ _ (changeOfVertex F) (changeOfVertex_ideal F hc J).symm

theorem quotientChangeOfVertex_directions (F : homogeneousSubmodule (Fin (n+1)) k 2)
    (hc : vertexScalar F ≠ 0) (J : Ideal (MvPolynomial (Fin n) k)) (P : MvPolynomial (Fin n) k) :
    quotientChangeOfVertex F hc J (Ideal.Quotient.mk _ (rename Fin.succ P)) =
      Ideal.Quotient.mk _ (Polynomial.C P) := by
  change Ideal.Quotient.mk _ (changeOfVertex F (rename Fin.succ P)) = _
  rw [changeOfVertex_directions]

end FanoThreefolds.PanelE.GenusSix.Square
