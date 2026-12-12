import Mathlib.AlgebraicGeometry.AffineScheme

open AlgebraicGeometry

universe u v
namespace FanoThreefolds.PanelE.GenusSeven.Spinor

/-- The zero prime of the coordinate ring gives one point in every
distinguished open defined by a nonzero function on the affine open. -/
theorem affine_point_of_nonzero_sections {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (domain : IsDomain Γ(X, U)) :
    ∃ x : X, ∀ f : Γ(X, U), f ≠ 0 → x ∈ X.basicOpen f := by
  letI : IsDomain Γ(X, U) := domain
  let η : PrimeSpectrum Γ(X, U) := ⟨⊥, inferInstance⟩
  refine ⟨hU.fromSpec η, ?_⟩
  intro f hf
  apply hU.fromSpec.mem_preimage.mp
  rw [hU.fromSpec_preimage_basicOpen f]
  change f ∉ (⊥ : Ideal Γ(X, U))
  simpa only [Submodule.mem_bot] using hf

/-- A point common to the principal overlaps belongs to every member
of the given family of opens. -/
theorem common_point_of_basicOpen_overlaps {X : Scheme.{u}} {ι : Type v}
    (U : X.Opens) (V : ι → X.Opens) (f : ι → Γ(X, U))
    (overlap : ∀ i, U ⊓ V i = X.basicOpen (f i))
    (point : ∃ x : X, ∀ i, x ∈ X.basicOpen (f i)) :
    ∃ x : X, ∀ i, x ∈ V i := by
  obtain ⟨x, hx⟩ := point
  refine ⟨x, fun i => ?_⟩
  have bound : X.basicOpen (f i) ≤ V i := (overlap i).ge.trans inf_le_right
  exact bound (hx i)

end FanoThreefolds.PanelE.GenusSeven.Spinor
