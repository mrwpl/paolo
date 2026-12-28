import RationalCurves.ImageChartRing

/-! A nonradial polynomial tuple is nonconstant on the actual affine
piece of its image, even in positive characteristic. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open AffinePoint Extension
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

namespace Parametrization
variable {A} (T : A.Parametrization)

theorem pull_varies :
    ∃ j, ∀ a : K, T.pull (A.ratioOn j) ≠ scalars T.p a := by
  obtain ⟨j,hj⟩ := T.sol.2.2.2.2.2
  refine ⟨j,fun a ha => hj ?_⟩
  have e : T.Q j = T.Q A.l * Polynomial.C a := by
    apply IsLocalization.injective (Localization.Away T.p)
      (powers_le_nonZeroDivisors_of_noZeroDivisors T.np)
    rw [map_mul,T.fraction,ha]
    rfl
  have t : T.α (A.seedValues j) = T.α (A.seedValues A.l) * a := by
    rw [← T.sol.1 j,e,Polynomial.coeff_mul_C,T.sol.1]
  rw [e,t,map_mul]
  ring

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
