import Negativity.SurfaceExceptionalPrincipalTargetPrime
import Negativity.SurfaceExceptionalCodimOneLift
import Negativity.NegativityReductionHorizontalPositive
import Negativity.NegativityReductionProperSupport

/-! The horizontal component of a principal base divisor supplies an actual
point of the adjusted Cartier support in the closed fiber. This does not
assert that the point lies on any prescribed exceptional component. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace

namespace Negativity

universe u

theorem adjusted_support_meets_fiber_of_base_nonunit
    {Y X : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral X] [IsLocallyNoetherian X]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (n b a : ℕ) (hn : 0 < n) (hb : 0 < b) (ha : 0 < a)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : X) (hxU : x ∈ U)
    (g : Γ(X, U)) (hg0 : g ≠ 0)
    (hgv : ¬ IsUnit (X.presheaf.germ U x hxU g))
    (P : CartierPresentation
      ((b • (n • D)) + principalQWeilDivisor Y
        ((birationalMorphism_functionFieldEquiv f hf
          (X.germToFunctionField U g)) ^ a)))
    (heffV : ∀ w : Y, w ∈ f ⁻¹ᵁ U →
      0 ≤ (((((b • (n • D)) + principalQWeilDivisor Y
        ((birationalMorphism_functionFieldEquiv f hf
          (X.germToFunctionField U g)) ^ a)) : QWeilDivisor Y) :
        AlgebraicCycle Y ℚ) w)) :
    ∃ z : Y, f.base z = x ∧ z ∈ P.effectiveSupport := by
  obtain ⟨z₀, hz₀U, hz₀co, hxspec, hgzero⟩ :=
    exists_codim_one_base_zero_specializing_to U hU x hxU g hg0 hgv
  obtain ⟨y, hy, hyco⟩ :=
    birational_codimOne_source_point hnormalX f hf z₀ hz₀co
  subst z₀
  have hyU : f.base y ∈ U := hz₀U
  have hyzero : ¬ IsUnit
      (X.presheaf.germ U (f.base y) hyU g) := by
    exact hgzero
  have hxco : coheight (f.base y) = 1 := hz₀co
  have hpos := adjusted_divisor_positive_at_horizontal_base_zero
    hnormalY hnormalX f hf D hpush n b a hn hb ha U g hg0
    y hyco hxco hyU hyzero
  have hspec : f.base y ⤳ x := by
    exact specializes_iff_mem_closure.mpr hxspec
  exact P.effectiveSupport_meets_specialized_proper_fiber
    hnormalY f U heffV y hyU hpos x hxU hspec

end Negativity
