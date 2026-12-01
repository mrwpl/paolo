import Negativity.SurfaceExceptionalSupportFiberCurve
import Negativity.SurfaceExceptionalImageClosed
import Negativity.NegativityReductionExceptionalNonQuasiFinite

/-! In a normal surface birational fiber containing an exceptional prime,
every adjusted Cartier support point specializes to a closed support point
on some codimension-one curve of that fiber. The resulting curve need not
be a zero-coefficient component of the adjusted divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.effectiveSupport_meets_some_exceptional_curve
    {k : Type u} [Field k]
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian X]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : X.Opens)
    (heffV : ∀ w : Y, w ∈ f ⁻¹ᵁ U →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (y₀ : Y) (hy₀ : coheight y₀ = 1)
    (hex : coheight (f.base y₀) ≠ 1)
    (hxU : f.base y₀ ∈ U)
    (z : Y) (hzx : f.base z = f.base y₀)
    (hzSupp : z ∈ P.effectiveSupport) :
    ∃ y z' : Y, coheight y = 1 ∧ f.base y = f.base y₀ ∧
      IsClosed ({z'} : Set Y) ∧ f.base z' = f.base y₀ ∧
      z' ∈ P.effectiveSupport ∧ z' ∈ closure ({y} : Set Y) := by
  have hxclosed : IsClosed ({f.base y₀} : Set X) :=
    exceptional_prime_image_isClosed_of_dim_two hX f hf y₀ hy₀ hex
  have hxng : f.base y₀ ≠ genericPoint X := by
    intro hg
    have hygen := birational_preimage_genericPoint_eq_genericPoint f hf y₀ hg
    have hzero : coheight y₀ = 0 := by
      rw [hygen]
      exact coheight_top Y
    exact one_ne_zero (hy₀.symm.trans hzero)
  exact P.effectiveSupport_meets_fiber_curve_of_no_quasiFinite
    sY hnormalY hY f hf U heffV (f.base y₀) hxclosed hxng hxU
    (fun z hz => birational_not_quasiFiniteAt_in_exceptional_prime_fiber
      hnormalX f hf y₀ hy₀ hex z hz)
    z hzx hzSupp

end Negativity
