import RationalCurves.WeightDetection
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Weighted substitutions commute with the coefficient projections.
In particular surjectivity descends to each individual weight. -/

open MvPolynomial
namespace RationalCurves.Jets
noncomputable section
variable {σ τ D R : Type*} [CommRing D] [CommRing R]
  {w : σ → ℕ} {v : τ → ℕ}
  {φ : MvPolynomial σ D →+* MvPolynomial τ R}

def Graded (w : σ → ℕ) (v : τ → ℕ) (φ : MvPolynomial σ D →+* MvPolynomial τ R) : Prop :=
  (∀ d, (φ (C d)).IsWeightedHomogeneous v 0) ∧
  (∀ i, (φ (X i)).IsWeightedHomogeneous v (w i))

theorem Graded.commutes (h : Graded w v φ) :
    (Polynomial.mapRingHom φ).comp (dilate w Polynomial.C Polynomial.X) =
      (dilate v Polynomial.C Polynomial.X).comp φ := by
  apply MvPolynomial.ringHom_ext
  · intro d
    simp only [RingHom.comp_apply,dilate_C,dilate_apply v Polynomial.C Polynomial.X (h.1 d),
      pow_zero,one_mul,Polynomial.coe_mapRingHom,Polynomial.map_C]
  · intro i
    simp only [RingHom.comp_apply,dilate_X,dilate_apply v Polynomial.C Polynomial.X (h.2 i),
      Polynomial.coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C]

theorem Graded.component (h : Graded w v φ) (p : MvPolynomial σ D) (m : ℕ) :
    φ (weightedHomogeneousComponent w m p) = weightedHomogeneousComponent v m (φ p) := by
  rw [← formal_coeff,← formal_coeff,← Polynomial.coeff_map]
  exact congrArg (fun p => Polynomial.coeff p m) (DFunLike.congr_fun h.commutes p)

theorem Graded.image (h : Graded w v φ) {m : ℕ} {p : MvPolynomial σ D}
    (hp : p.IsWeightedHomogeneous w m) : (φ p).IsWeightedHomogeneous v m := by
  have he := h.component p m
  rw [hp.weightedHomogeneousComponent_same] at he
  exact he.symm ▸ weightedHomogeneousComponent_isWeightedHomogeneous (w := v) m (φ p)

theorem Graded.preimage (h : Graded w v φ) (hs : Function.Surjective φ) {m : ℕ}
    {q : MvPolynomial τ R} (hq : q.IsWeightedHomogeneous v m) :
    ∃ p, IsWeightedHomogeneous w p m ∧ φ p = q := by
  obtain ⟨p,rfl⟩ := hs q
  exact ⟨_,weightedHomogeneousComponent_isWeightedHomogeneous (w := w) m p,
    (h.component p m).trans hq.weightedHomogeneousComponent_same⟩

end
end RationalCurves.Jets
