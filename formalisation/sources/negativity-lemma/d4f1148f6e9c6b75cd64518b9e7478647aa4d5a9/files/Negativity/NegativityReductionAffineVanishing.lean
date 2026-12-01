import Negativity.ExceptionalCycleFiniteProduct
import Negativity.AffinePointUnitCriterion

/-! A single nonzero regular function can vanish at finitely many
nongeneric points of an affine open of an integral scheme. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem exists_affineSection_nonzero_vanishing_on_finite_points
    (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Finset U)
    (hs : ∀ x : U, x ∈ s → (x : X) ≠ genericPoint X) :
    ∃ g : Γ(X, U), g ≠ 0 ∧
      ∀ x : U, x ∈ s →
        ¬ IsUnit (X.presheaf.germ U x x.2 g) := by
  classical
  let R := Γ(X, U)
  letI : IsDomain R := IsIntegral.component_integral U
  let t : Finset (Ideal R) :=
    s.image (fun x => (hU.primeIdealOf x).asIdeal)
  have ht : ∀ I ∈ t, I ≠ ⊥ := by
    intro I hI
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hI
    exact affinePoint_prime_ne_bot_of_ne_genericPoint X U hU x (hs x hx)
  obtain ⟨g, hg0, hg⟩ :=
    exists_nonzero_mem_all_finite_nonzero_ideals t ht
  refine ⟨g, hg0, ?_⟩
  intro x hx
  apply (mem_affinePointPrime_iff_not_isUnit_germ X U hU x g).mp
  exact hg _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

end Negativity
