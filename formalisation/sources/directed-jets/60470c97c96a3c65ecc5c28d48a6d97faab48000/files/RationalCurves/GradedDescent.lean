import RationalCurves.TupleTransport
import RationalCurves.GradedSubstitution

/-! Descent of weights to the change of free coordinates. Lift each
generator in its own weight along the surjective ambient chart. -/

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

theorem map_graded (α : D →+* R) :
    Graded wt wt (map α : Parameters k U D →+* Parameters k U R) := by
  constructor
  · intro d
    rw [map_C]
    exact isWeightedHomogeneous_C _ _
  · intro i
    rw [map_X]
    exact isWeightedHomogeneous_X _ _ _

theorem chart_block_weight (hx : Graded wt wt (tupleMap x).toRingHom) (b : Fin k × I) :
    IsWeightedHomogeneous wt (block x b) (wt b) := by
  rw [← tupleMap_X]
  exact hx.2 b

theorem Transports.graded (h : Transports α β c x y φ)
    (g : Generates y) (hx : Graded wt wt (tupleMap x).toRingHom)
    (hy : Graded wt wt (tupleMap y).toRingHom) :
    Graded wt wt φ.toRingHom := by
  let ψ := φ.toRingHom.comp ((map β).comp (tupleMap y).toRingHom)
  have hψ : Graded wt wt ψ := by
    constructor
    · intro e
      change IsWeightedHomogeneous wt (φ (map β (tupleMap y (C e)))) 0
      rw [show tupleMap y (C e) = C e from (tupleMap y).commutes e,map_C,
        show φ (C (β e)) = C (β e) from φ.commutes _]
      exact isWeightedHomogeneous_C _ _
    · intro b
      change IsWeightedHomogeneous wt (φ (map β (tupleMap y (X b)))) _
      rw [tupleMap_X,h b]
      exact ((map_graded α).image (chart_block_weight hx b)).C_mul _
  constructor
  · intro a
    change IsWeightedHomogeneous wt (φ (C a)) _
    rw [show φ (C a) = C a from φ.commutes a]
    exact isWeightedHomogeneous_C _ _
  · intro j
    obtain ⟨p,hp,he⟩ := hy.preimage g (isWeightedHomogeneous_X E wt j)
    have e := hψ.image hp
    change IsWeightedHomogeneous wt (φ.toRingHom (map β ((tupleMap y).toRingHom p))) _ at e
    rwa [he,map_X] at e

end
end RationalCurves.Jets
