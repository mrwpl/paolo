import RationalCurves.WeightedFrames

/-!
# Expanded local polynomial, representation and overlap audit

The contraction to finite multisums in the statement uses ordinary
natural exponents, and the negative power is taken in units.
-/

open AlgebraicGeometry Matrix MvPolynomial
open scoped Classical
namespace RationalCurves.Weights

variable {k r : ℕ} [NeZero k] (W : Weights k) (m : ℕ)
variable {R : Type*} [CommRing R]

theorem rank_checked (r : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (MvPolynomial.weightedHomogeneousSubmodule R
      (fun x : Fin k × Fin r => W.w x.1) m) = Fintype.card (W.Mon r m) :=
  W.space_rank R r m

theorem transition_checked (g : GL (Fin r) R) (M N : W.Mon r m) :
    (W.frameMatrix m r R g).val M N =
    coeff (Finsupp.equivFunOnFinite.symm M.exp)
      (∏ x : Fin k × Fin r, (∑ j : Fin r, C ((g⁻¹).val x.2 j) * X (x.1, j)) ^ N.exp x) :=
  W.frameMatrix_entry m g M N

variable [NeZero r]

theorem character_checked (g : GL (Fin r) R) :
    (LinearMap.det (W.frameAction m r R g) =
      (Matrix.det (g⁻¹).val) ^ W.exponent r m) ∧
    (Matrix.det (W.frameMatrix m r R g).val =
      ((g.det ^ (-(W.exponent r m : ℤ)) : Rˣ).val)) ∧
    r * W.exponent r m = ∑ M : W.Mon r m, ∑ x : Fin k × Fin r, M.exp x :=
  ⟨W.frame_determinant m g, congrArg Units.val (W.frameMatrix_det m g),
    W.exponent_from_scalars r m⟩

theorem overlaps_checked {X : Scheme} {J : Type*} {U : Charts X J}
    (T : Frames U (Fin r)) (i j : J) (V : X.Opens) (hi : V ≤ U.domain i) (hj : V ≤ U.domain j) :
    ((W.polynomialFrames m T).change i j V hi hj).det =
      (T.change i j V hi hj).det ^
        (-((∑ M : W.Mon r m, ∑ q : Fin k, M.exp (q, (0 : Fin r)) : ℕ) : ℤ)) := by
  change (W.polynomialFrames m T).det.change i j V hi hj = _
  rw [W.polynomialFrames_det]
  rfl

#check @basis_monomial
#check @frameAction_apply
#check @frameMatrix_map
#check @frameMatrix_det
#check @polynomialFrames_det
#print axioms basis_monomial
#print axioms space_rank
#print axioms substitute_preserves
#print axioms pull_scalar
#print axioms character_scalar
#print axioms character_diagonal
#print axioms scalar_comparison
#print axioms character_map
#print axioms character_shear
#print axioms character_eq
#print axioms frameAction_apply
#print axioms frameMatrix_entry
#print axioms frameMatrix_map
#print axioms frame_determinant
#print axioms frameMatrix_det
#print axioms exponent_from_scalars
#print axioms polynomialFrames_det
#print axioms rank_checked
#print axioms transition_checked
#print axioms character_checked
#print axioms overlaps_checked

end RationalCurves.Weights
