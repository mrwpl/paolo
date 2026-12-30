import RationalCurves.WeightedFrames
import RationalCurves.OrdinaryFiltration
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant under nonlinear jet transitions

Version 13, lines 341–360. Rows and columns are labelled by actual monomials.
The inverse change of variables on functions is linear in each block up to
terms of ordinary order ≥ 2. Its matrix is triangular by ordinary degree, and
its diagonal blocks coincide with those computed in the weighted lemma.
-/

open MvPolynomial Matrix RationalCurves.Ordinary
open scoped Classical
namespace RationalCurves.Weights
noncomputable section

variable {k r : ℕ} [NeZero k] (W : Weights k) {R : Type*} [CommRing R]

/-- The correction to the linear part of a coordinate substitution. -/
structure Correction (r : ℕ) (R : Type*) [CommRing R] where
  term : Index k r → MvPolynomial (Index k r) R
  weight : ∀ x, IsWeightedHomogeneous (W.block r) (term x) (W.block r x)
  order : ∀ x, AtLeast 2 (term x)

variable (m : ℕ) (g : GL (Fin r) R) (Φ : W.Correction r R)

def corrected (x : Index k r) := linearForm (g⁻¹).val x + Φ.term x

/-- A nonlinear term of weight w only involves variables of strictly
smaller weights. For jets this means precisely earlier blocks. -/
theorem earlier (x : Index k r) (d : Index k r →₀ ℕ) (hd : d ∈ (Φ.term x).support)
    (y : Index k r) (hy : 0 < d y) : W.block r y < W.block r x := by
  have hwt := Φ.weight x (mem_support_iff.mp hd)
  rw [weight_finsupp, weight] at hwt
  have hdeg := Φ.order x d hd
  rw [Finsupp.degree_eq_sum] at hdeg
  let f := fun i : Index k r => (W.w i.1 - 1) * d i
  have he : (∑ i, f i) + (∑ i, d i) = W.block r x := by
    rw [← Finset.sum_add_distrib, ← hwt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show f i = (W.w i.1 - 1) * d i from rfl, ← Nat.succ_mul,
      Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ W.w i.1 from W.pos _)]
  have hl : W.w y.1 - 1 ≤ ∑ i, f i :=
    (Nat.le_mul_of_pos_right _ hy).trans
      (Finset.single_le_sum (f := f) (fun i _ => Nat.zero_le _) (Finset.mem_univ y))
  change W.w y.1 < W.block r x
  omega

theorem corrected_leading (x : Index k r) :
    Leading 1 (W.corrected g Φ x) (linearForm (g⁻¹).val x) :=
  Leading.linear (IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_X _ _).C_mul _) (Φ.order x)

theorem corrected_weight (x : Index k r) :
    IsWeightedHomogeneous (W.block r) (W.corrected g Φ x) (W.block r x) :=
  (W.form_weight _ x).add (Φ.weight x)

theorem corrected_preserves (p : MvPolynomial (Index k r) R) (h : p ∈ W.space R r m) :
    aeval (W.corrected g Φ) p ∈ W.space R r m := by
  change IsWeightedHomogeneous (W.block r) p m at h
  change IsWeightedHomogeneous (W.block r) _ m
  refine IsWeightedHomogeneous.induction_on
    (motive := fun f _ => IsWeightedHomogeneous (W.block r) (aeval (W.corrected g Φ) f) m)
    ?_ ?_ ?_ h
  · rw [map_zero]
    exact isWeightedHomogeneous_zero _ _ _
  · intro f h _ _ hf hh
    rw [map_add]
    exact hf.add hh
  · intro d a hd
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have prod := IsWeightedHomogeneous.prod Finset.univ
      (fun x => W.corrected g Φ x ^ d x) (fun x => d x • W.block r x)
      (fun x _ => (W.corrected_weight g Φ x).pow (d x))
    rw [Finsupp.weight_eq_sum] at hd
    rw [hd] at prod
    exact prod.C_mul a

def correctedPull : Module.End R (W.space R r m) :=
  (aeval (W.corrected g Φ)).toLinearMap.restrict (W.corrected_preserves m g Φ)

def correctedMatrix : Matrix (W.Mon r m) (W.Mon r m) R :=
  LinearMap.toMatrix (W.monomialBasis R r m) (W.monomialBasis R r m) (W.correctedPull m g Φ)

theorem corrected_entry (M N : W.Mon r m) :
    W.correctedMatrix m g Φ M N =
      coeff (W.multi M) (∏ x, W.corrected g Φ x ^ N.exp x) := by
  rw [correctedMatrix, LinearMap.toMatrix_apply, repr_coeff]
  change coeff _ (aeval _ (W.monomialBasis R r m N).val) = _
  rw [basis_monomial, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem monomial_leading (N : W.Mon r m) :
    Leading (W.degree N) (∏ x, W.corrected g Φ x ^ N.exp x)
      (∏ x, linearForm (g⁻¹).val x ^ N.exp x) :=
  Leading.product Finset.univ N.exp _ _ (W.corrected_leading g Φ)

theorem degree_multi (M : W.Mon r m) : (W.multi M).degree = W.degree M :=
  Finsupp.degree_eq_sum _

def degreeBlock (M : W.Mon r m) : ℕᵒᵈ := OrderDual.toDual (W.degree M)

theorem corrected_triangular :
    (W.correctedMatrix m g Φ).BlockTriangular (W.degreeBlock (r := r) m) := by
  intro M N h
  rw [corrected_entry]
  apply (W.monomial_leading m g Φ N).left.vanish
  rw [W.degree_multi]
  exact h

theorem equal_entry (M N : W.Mon r m) (h : W.degree M ≤ W.degree N) :
    W.correctedMatrix m g Φ M N = (W.frameMatrix m r R g).val M N := by
  rw [W.corrected_entry, W.frameMatrix_entry]
  apply (W.monomial_leading m g Φ N).coeff_eq
  rwa [W.degree_multi]

theorem corrected_det :
    (W.correctedMatrix m g Φ).det = (W.frameMatrix m r R g).val.det := by
  have h₁ := W.corrected_triangular m g Φ
  have h₂ : (W.frameMatrix m r R g).val.BlockTriangular (W.degreeBlock (r := r) m) := by
    intro M N h
    rw [← W.equal_entry m g Φ M N (le_of_lt (show W.degree M < W.degree N from h))]
    exact h₁ h
  rw [h₁.det, h₂.det]
  refine Finset.prod_congr rfl fun a _ => ?_
  apply congrArg Matrix.det
  ext M N
  apply W.equal_entry m g Φ M.val N.val
  exact le_of_eq (congrArg OrderDual.ofDual (M.property.trans N.property.symm))

/-- The actual substitution on the weight piece has the same determinant
as the linear substitution, in every characteristic and including m = 0. -/
theorem nonlinear_determinant [NeZero r] :
    LinearMap.det (W.correctedPull m g Φ) =
      (g.det ^ (-(W.exponent r m : ℤ)) : Rˣ).val := by
  rw [← LinearMap.det_toMatrix (W.monomialBasis R r m)]
  exact (W.corrected_det m g Φ).trans (congrArg Units.val (W.frameMatrix_det m g))

open AlgebraicGeometry

/-- Application on a scheme cover, with the nonlinear changes given
locally on each overlap. The comparison of the determinant lines is exact. -/
theorem nonlinear_overlap [NeZero r] {X : Scheme} {J : Type*} {U : Charts X J}
    (E : Frames U (Fin r)) (F : Frames U (W.Mon r m))
    (changes : ∀ i j V hi hj, ∃ Ψ : W.Correction r Γ(X, V),
      (F.change i j V hi hj).val = W.correctedMatrix m (E.change i j V hi hj) Ψ) :
    F.det = E.det.power (-(W.exponent r m : ℤ)) := by
  rw [← W.polynomialFrames_det m E]
  apply LineFrames.ext
  funext i j V hi hj
  obtain ⟨Ψ,hΨ⟩ := changes i j V hi hj
  apply Units.ext
  change (F.change i j V hi hj).val.det = (W.frameMatrix m r _ (E.change i j V hi hj)).val.det
  rw [hΨ, W.corrected_det]

end
end RationalCurves.Weights
