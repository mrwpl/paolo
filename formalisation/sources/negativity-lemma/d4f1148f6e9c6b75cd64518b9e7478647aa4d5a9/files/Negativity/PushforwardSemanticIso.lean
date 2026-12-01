import Negativity.PushforwardSemanticCoeff

/-! A residue-field isomorphism removes the degree weight in the cycle map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem residueDegree_eq_one_of_isIso {Y X : Scheme.{u}} (f : Y ⟶ X)
    (y : Y) [IsIso (f.residueFieldMap y)] : f.residueDegree y = 1 := by
  unfold Scheme.Hom.residueDegree
  letI := (f.residueFieldMap y).hom.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    (ConcreteCategory.bijective_of_isIso (f.residueFieldMap y))

/-- At a codimension-preserving point with isomorphic residue fields, the
cycle-map weight is exactly one. -/
theorem mapCoeff_eq_one_of_isIso {Y X : Scheme.{u}} (f : Y ⟶ X)
    (y : Y) [IsIso (f.residueFieldMap y)]
    (hy : Order.coheight y = Order.coheight (f.base y)) :
    AlgebraicCycle.mapCoeff f (fun z => Order.coheight z)
      (fun z => Order.coheight z) y = 1 := by
  simp [AlgebraicCycle.mapCoeff, hy, residueDegree_eq_one_of_isIso]

/-- On a singleton fiber at which the map is an isomorphism on residue
fields and preserves codimension, proper cycle pushforward preserves the
prime coefficient exactly. -/
theorem pushforwardCycle_apply_of_singleton_iso {Y X : Scheme.{u}}
    (f : Y ⟶ X) [QuasiCompact f] (D : QWeilDivisor Y)
    (y : Y) (x : X) (hy : f.base y = x)
    (hunique : ∀ z : Y, f.base z = x → z = y)
    [IsIso (f.residueFieldMap y)]
    (hcodim : Order.coheight y = Order.coheight x) :
    (pushforwardCycle f D) x = (D : AlgebraicCycle Y ℚ) y := by
  rw [pushforwardCycle_apply]
  have hs : f.base ⁻¹' {x} = {y} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨hunique z, fun hz => hz ▸ hy⟩
  rw [hs]
  simp [hcodim, hy, residueDegree_eq_one_of_isIso]

end Negativity
