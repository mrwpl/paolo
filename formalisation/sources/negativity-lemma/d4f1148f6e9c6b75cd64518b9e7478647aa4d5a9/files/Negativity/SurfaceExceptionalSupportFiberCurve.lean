import Negativity.SurfaceExceptionalClosedSupportPoint
import Negativity.SurfaceExceptionalNonQuasiFiniteCurve

/-! A support point in a closed proper surface fiber specializes to a closed
support point. If the morphism has no quasi-finite point in that fiber,
the closed support point lies on an actual codimension-one fiber curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.effectiveSupport_meets_fiber_curve_of_no_quasiFinite
    {k : Type u} [Field k]
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian Y]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : X.Opens)
    (heffV : ∀ w : Y, w ∈ f ⁻¹ᵁ U →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (x : X) (hxclosed : IsClosed ({x} : Set X))
    (hxng : x ≠ genericPoint X) (hxU : x ∈ U)
    (hnqfiber : ∀ z : Y, f.base z = x → ¬ f.QuasiFiniteAt z)
    (z : Y) (hzx : f.base z = x)
    (hzSupp : z ∈ P.effectiveSupport) :
    ∃ y z' : Y, coheight y = 1 ∧ f.base y = x ∧
      IsClosed ({z'} : Set Y) ∧ f.base z' = x ∧
      z' ∈ P.effectiveSupport ∧ z' ∈ closure ({y} : Set Y) := by
  obtain ⟨z', hz'closed, hz'x, hz'Supp, -⟩ :=
    P.exists_closed_support_point_in_fiber sY hnormalY f U heffV
      x hxclosed hxU z hzx hzSupp
  obtain ⟨y, hyco, hyx, hycl⟩ :=
    closed_nonquasiFinite_fiber_point_on_curve hY f hf z' hz'closed
      (by simpa [hz'x] using hxng) (hnqfiber z' hz'x)
  exact ⟨y, z', hyco, hyx.trans hz'x, hz'closed, hz'x, hz'Supp, hycl⟩

end Negativity
