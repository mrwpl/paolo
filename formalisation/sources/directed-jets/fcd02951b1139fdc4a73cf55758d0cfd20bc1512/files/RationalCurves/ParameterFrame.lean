import RationalCurves.FirstTermDescent
import RationalCurves.DirectedJetDeterminants
import RationalCurves.WeightedMonomialLimit

/-! Jet parameters satisfy the correction hypotheses of the triangular
determinant calculation. We use inverse substitution on functions. -/

open MvPolynomial Matrix
namespace RationalCurves.Jets
noncomputable section

variable {k r : ℕ} [NeZero k] {R : Type*} [CommRing R]

theorem correction (φ : Parameters k (Fin r) R →ₐ[R] Parameters k (Fin r) R)
    (hf : Graded wt wt φ.toRingHom) (g : GL (Fin r) R)
    (hl : ∀ (q : Fin k) (a j : Fin r), linearAt (q,a) (φ (X (q,j))) = (g⁻¹).val j a) :
    ∃ Φ : (Weights.jet k).Correction r R,
      φ = aeval ((Weights.jet k).corrected g Φ) := by
  let t := fun x : Fin k × Fin r =>
    φ (X x) - firstForm x.1 (fun a => (g⁻¹).val x.2 a)
  have hw (x : Fin k × Fin r) :
      IsWeightedHomogeneous wt (φ (X x)) (x.1.val+1) := hf.2 x
  let Φ : (Weights.jet k).Correction r R :=
    ⟨t, fun x => (hw x).sub (first_weight _ _),fun x =>
      remainder_order x.1 _ (hw x) (fun a => hl x.1 a x.2)⟩
  refine ⟨Φ, MvPolynomial.algHom_ext (fun x => ?_)⟩
  rw [aeval_X]
  change φ (X x) = firstForm x.1 _ + (φ (X x) - firstForm x.1 (fun a => (g⁻¹).val x.2 a))
  exact (add_sub_cancel _ _).symm

end
end RationalCurves.Jets
