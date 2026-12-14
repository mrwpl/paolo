import FanoThreefolds.NativeGenusSixConstructionCompletedSquare
import Mathlib.RingTheory.AdjoinRoot

universe u

namespace FanoThreefolds.PanelE.GenusSix.Square

section Directions

variable {R : Type u} [CommRing R]

private noncomputable def quotientBeforeReduction (J : Ideal R) (f : Polynomial R) :
    Polynomial R ⧸ (J.map Polynomial.C ⊔ Ideal.span {f}) ≃+*
      AdjoinRoot f ⧸ J.map (AdjoinRoot.of f) :=
  ((Ideal.quotEquivOfEq (sup_comm (J.map Polynomial.C) (Ideal.span {f}))).trans
    (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {f}) (J.map Polynomial.C)).symm).trans
    (AdjoinRoot.quotMapOfEquivQuotMapCMapMk J f).symm

private theorem quotientBeforeReduction_mk (J : Ideal R) (f p : Polynomial R) :
    quotientBeforeReduction J f (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (AdjoinRoot.mk f p) := by
  let I : Ideal (Polynomial R) := J.map Polynomial.C
  let P : Ideal (Polynomial R) := Ideal.span {f}
  change (AdjoinRoot.quotMapOfEquivQuotMapCMapMk J f).symm
    ((DoubleQuot.quotQuotEquivQuotSup P I).symm
      (Ideal.quotEquivOfEq (sup_comm I P) (Ideal.Quotient.mk _ p))) = _
  rw [Ideal.quotEquivOfEq_mk, DoubleQuot.quotQuotEquivQuotSup_symm_quotQuotMk] <;>
    exact AdjoinRoot.quotMapOfEquivQuotMapCMapMk_symm_mk J f (AdjoinRoot.mk f p)

private noncomputable def polynomialReduction (J : Ideal R) (f : Polynomial R) :
    Polynomial R ⧸ (J.map Polynomial.C ⊔ Ideal.span {f}) ≃+*
      AdjoinRoot (f.map (Ideal.Quotient.mk J)) :=
  (quotientBeforeReduction J f).trans (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot J f)

private theorem polynomialReduction_mk (J : Ideal R) (f p : Polynomial R) :
    polynomialReduction J f (Ideal.Quotient.mk _ p) =
      AdjoinRoot.mk (f.map (Ideal.Quotient.mk J)) (p.map (Ideal.Quotient.mk J)) :=
  (congrArg (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot J f)
    (quotientBeforeReduction_mk J f p)).trans
    (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot_mk_of J f p)

noncomputable abbrev directionEquation (J : Ideal R) (q : R) : Polynomial (R ⧸ J) :=
  (Polynomial.X ^ 2 - Polynomial.C q).map (Ideal.Quotient.mk J)

theorem directionEquation_eq (J : Ideal R) (q : R) :
    directionEquation J q = Polynomial.X ^ 2 - Polynomial.C (Ideal.Quotient.mk J q) := by
  rw [directionEquation, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

/-- Quotienting by the direction equations gives the monic quadratic algebra over R/J. -/
noncomputable def algebraOverDirections (J : Ideal R) (q : R) :
    (Polynomial R ⧸ (J.map (Polynomial.C : R →+* Polynomial R) ⊔
      Ideal.span {Polynomial.X ^ 2 - Polynomial.C q} : Ideal (Polynomial R))) ≃ₐ[R]
      AdjoinRoot (directionEquation J q) :=
  AlgEquiv.ofRingEquiv (f := polynomialReduction J (Polynomial.X ^ 2 - Polynomial.C q))
    (fun r => by
      change polynomialReduction J _ (Ideal.Quotient.mk _ (Polynomial.C r)) = _
      rw [polynomialReduction_mk, Polynomial.map_C] <;> rfl)

theorem algebraOverDirections_base (J : Ideal R) (q r : R) :
    algebraOverDirections J q (Ideal.Quotient.mk _ (Polynomial.C r)) =
      AdjoinRoot.of (directionEquation J q) (Ideal.Quotient.mk J r) :=
  (algebraOverDirections J q).commutes r

theorem algebraOverDirections_variable (J : Ideal R) (q : R) :
    algebraOverDirections J q (Ideal.Quotient.mk _ Polynomial.X) = AdjoinRoot.root (directionEquation J q) := by
  change polynomialReduction J _ (Ideal.Quotient.mk _ Polynomial.X) = _
  rw [polynomialReduction_mk, Polynomial.map_X, AdjoinRoot.mk_X]

theorem directionRoot_square (J : Ideal R) (q : R) :
    AdjoinRoot.root (directionEquation J q) ^ 2 =
      AdjoinRoot.of (directionEquation J q) (Ideal.Quotient.mk J q) := by
  let f := directionEquation J q
  have h : AdjoinRoot.mk f (Polynomial.X ^ 2 - Polynomial.C (Ideal.Quotient.mk J q)) = 0 :=
    (congrArg (AdjoinRoot.mk f) (directionEquation_eq J q)).symm.trans (AdjoinRoot.mk_self (f := f))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

/-- The basis works for every direction ideal, including the zero-ring quotient. -/
theorem directionRoot_basis (J : Ideal R) (q : R) :
    ∃ b : Module.Basis (Fin 2) (R ⧸ J) (AdjoinRoot (directionEquation J q)),
      b 0 = 1 ∧ b 1 = AdjoinRoot.root (directionEquation J q) := by
  let B := R ⧸ J
  let f := directionEquation J q
  rcases subsingleton_or_nontrivial B with hB | hB
  · letI : Subsingleton B := hB
    letI : Subsingleton (AdjoinRoot f) := Module.subsingleton B _
    let b : Module.Basis (Fin 2) B (AdjoinRoot f) :=
      .ofRepr (Module.subsingletonEquiv B (AdjoinRoot f) (Fin 2))
    exact ⟨b, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · letI : Nontrivial (R ⧸ J) := hB
    have monic : f.Monic := by
      change (directionEquation J q).Monic
      rw [directionEquation_eq]
      exact Polynomial.monic_X_pow_sub_C (Ideal.Quotient.mk J q) (by decide : 2 ≠ 0)
    let pb := AdjoinRoot.powerBasis' monic
    have dim : pb.dim = 2 := by
      change (directionEquation J q).natDegree = 2
      rw [directionEquation_eq, Polynomial.natDegree_X_pow_sub_C]
    let e := finCongr dim
    refine ⟨pb.basis.reindex e, ?_, ?_⟩
    · rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
      exact pow_zero _
    · rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
      exact pow_one _

end Directions

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- The completed-square comparison on the original homogeneous coordinate quotient. -/
noncomputable def specialCoordinateAlgebra
    (F : MvPolynomial.homogeneousSubmodule (Fin (n+1)) k 2) (hc : vertexScalar F ≠ 0)
    (J : Ideal (MvPolynomial (Fin n) k)) :
    (MvPolynomial (Fin (n+1)) k ⧸
      (J.map (MvPolynomial.rename (R := k) Fin.succ).toRingHom ⊔ Ideal.span {F.val})) ≃ₐ[k]
        AdjoinRoot (directionEquation J (branchForm F).val) :=
  (quotientChangeOfVertex F hc J).trans ((algebraOverDirections J (branchForm F).val).restrictScalars k)

theorem specialCoordinateAlgebra_directions
    (F : MvPolynomial.homogeneousSubmodule (Fin (n+1)) k 2) (hc : vertexScalar F ≠ 0)
    (J : Ideal (MvPolynomial (Fin n) k)) (p : MvPolynomial (Fin n) k) :
    specialCoordinateAlgebra F hc J (Ideal.Quotient.mk _ (MvPolynomial.rename Fin.succ p)) =
      AdjoinRoot.of _ (Ideal.Quotient.mk J p) := by
  change algebraOverDirections J (branchForm F).val
    (quotientChangeOfVertex F hc J (Ideal.Quotient.mk _ (MvPolynomial.rename Fin.succ p))) = _
  rw [quotientChangeOfVertex_directions, algebraOverDirections_base]

theorem specialCoordinateAlgebra_translated_vertex
    (F : MvPolynomial.homogeneousSubmodule (Fin (n+1)) k 2) (hc : vertexScalar F ≠ 0)
    (J : Ideal (MvPolynomial (Fin n) k)) :
    specialCoordinateAlgebra F hc J (Ideal.Quotient.mk _
      (MvPolynomial.X 0 + MvPolynomial.rename Fin.succ (translationForm F).val)) = AdjoinRoot.root _ := by
  change algebraOverDirections J (branchForm F).val (Ideal.Quotient.mk _ (changeOfVertex F
    (MvPolynomial.X 0 + MvPolynomial.rename Fin.succ (translationForm F).val))) = _
  rw [map_add, changeOfVertex_X, changeOfVertex_directions, sub_add_cancel, algebraOverDirections_variable]

end FanoThreefolds.PanelE.GenusSix.Square
