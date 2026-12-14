import FanoThreefolds.QuadricsConstructionCancellation
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- On every standard affine chart of the first quadric, the equation for
the second is a genuine nonzerodivisor in the affine coordinate ring. -/
theorem quadrics_second_chart_regular {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) (i : Fin 6) :
    IsRegular (chartPresentation (quadricIdeal k F).subschemeι i (dehomCoeff k i G)) := by
  let j := (quadricIdeal k F).subschemeι
  let φ := chartPresentation j i
  have ker : RingHom.ker φ = Ideal.span {dehomCoeff k i F} :=
    ker_chartPresentation_of_ker_app j i _ (ker_app_basicOpen_X_of_ker_eq_zeroScheme k F j
      (Scheme.IdealSheafData.ker_subschemeι _) i)
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  apply mem_nonZeroDivisors_iff_left.mpr
  intro z hz
  obtain ⟨a, rfl⟩ := chartPresentation_surjective j i z
  have hprod : dehomCoeff k i G * a ∈ RingHom.ker φ :=
    RingHom.mem_ker.mpr ((φ.map_mul _ _).trans hz)
  have ha : a ∈ RingHom.ker φ := by
    rw [ker, Ideal.mem_span_singleton] at hprod ⊢
    exact quadrics_dehom_cancel F G reg i a hprod
  exact RingHom.mem_ker.mp ha

end FanoThreefolds
