import RationalCurves.GradedDescent
import RationalCurves.FirstCoefficient

/-! First derivatives at the zero jets only see terms of ordinary
degree one. Compare two derivations on the ambient generators. -/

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

theorem linearAt_map (β : E →+* R) (p : Parameters k U E) (z : Fin k × U) :
    linearAt z (map β p) = β (linearAt z p) := by
  rw [linearAt_eq,linearAt_eq,coeff_map]

theorem origin_preserved (hg : Graded wt wt φ.toRingHom) (p : Parameters k U R) :
    constantCoeff (φ p) = constantCoeff p := by
  have h : constantCoeff.comp φ.toRingHom = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change constantCoeff (φ (C a)) = _
      rw [show φ (C a) = C a from φ.commutes _]
    · intro i
      rw [RingHom.comp_apply,constantCoeff_X]
      exact const_weight (hg.2 i) (Nat.succ_ne_zero _).symm
  exact DFunLike.congr_fun h p

theorem linearAt_induct [Fintype U] (g : Generates y)
    (hg : Graded wt wt φ.toRingHom) (q : Fin k) (a : U) (A : U → R)
    (hb : ∀ b, linearAt (q,a) (φ (map β (block y b))) =
      ∑ t, β (linearAt (q,t) (block y b)) * A t)
    (p : Parameters k U E) :
    linearAt (q,a) (φ (map β p)) = ∑ t, β (linearAt (q,t) p) * A t := by
  refine g.induct p (fun z =>
    linearAt (q,a) (φ (map β z)) = ∑ t, β (linearAt (q,t) z) * A t) ?_ hb ?_ ?_
  · intro d
    rw [map_C,show φ (C (β d)) = C (β d) from φ.commutes _]
    simp only [linearAt_C,map_zero,zero_mul,Finset.sum_const_zero]
  · intro p r hp hr
    simp only [map_add,hp,hr,add_mul,Finset.sum_add_distrib]
  · intro p r hp hr
    rw [map_mul,map_mul,linearAt_mul,hp,hr,origin_preserved hg,origin_preserved hg,
      constantCoeff_map,constantCoeff_map]
    simp only [linearAt_mul,map_mul,map_add,add_mul,Finset.sum_add_distrib,
      Finset.mul_sum,mul_assoc]

end
end RationalCurves.Jets
