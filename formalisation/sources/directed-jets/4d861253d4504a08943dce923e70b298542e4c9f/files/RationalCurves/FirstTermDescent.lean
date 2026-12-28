import RationalCurves.LinearCoefficientMap
import RationalCurves.HigherTerms

/-! The same linear matrix occurs at all orders. Higher terms in an
ambient coefficient cannot contribute to a first variation. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {D E R S : Type u} {I U : Type} [Fintype I] [CommRing D] [CommRing E] [CommRing R] [CommRing S]
  {k : ℕ}

variable {x : I → Trunc (Parameters k U D) (k+1)}
  {y : I → Trunc (Parameters k U E) (k+1)}
  {α : D →+* R} {β : E →+* R} {c : R}
  {φ : Parameters k U R →ₐ[R] Parameters k U R}

theorem Transports.linear [Fintype U] (h : Transports α β c x y φ)
    (g : Generates y) (hx : Graded wt wt (tupleMap x).toRingHom)
    (hy : Graded wt wt (tupleMap y).toRingHom)
    (q : Fin k) (a : U) (A : U → R)
    (hA : ∀ j, ∑ t, β (linearAt (q,t) (block y (q,j))) * A t =
      c * α (linearAt (q,a) (block x (q,j)))) (j : U) :
    linearAt (q,a) (φ (X (q,j))) = A j := by
  classical
  have hb (b : Fin k × I) : linearAt (q,a) (φ (map β (block y b))) =
      ∑ t, β (linearAt (q,t) (block y b)) * A t := by
    rw [h b,linearAt_mul,linearAt_C,mul_zero,add_zero,constantCoeff_C,linearAt_map]
    rcases b with ⟨w,i⟩
    by_cases e : q = w
    · subst w
      exact (hA i).symm
    have ew : wt (q,a) ≠ wt (w,i) := fun z => e (Fin.ext (Nat.succ.inj z))
    rw [linearAt_weight _ (chart_block_weight hx _) ew,map_zero,mul_zero]
    symm
    refine Finset.sum_eq_zero (fun t _ => ?_)
    rw [linearAt_weight _ (chart_block_weight hy _) (show wt (q,t) ≠ wt (w,i) from ew),
      map_zero,zero_mul]
  have ht := linearAt_induct g (h.graded g hx hy) q a A hb (X (q,j))
  simpa [linearAt_X] using ht

end
end RationalCurves.Jets
