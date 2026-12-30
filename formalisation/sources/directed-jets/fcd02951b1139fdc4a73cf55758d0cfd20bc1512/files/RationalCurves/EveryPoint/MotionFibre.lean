import RationalCurves.EveryPoint.SurfaceMovement
import RationalCurves.EveryPoint.SpecialFibre

/-! A fibre with two distinct images must contain an actual component
with nonconstant map. Repeated components are allowed. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {K : Type u} [Field K] [IsAlgClosed K] {B : SmoothProjectiveCurve K}
    {S : SmoothProjectiveSurface K} {X : SmoothProjectiveVariety K}
    (p : S.toScheme ⟶ B.toScheme) [hp : Surjective p] [p.IsOver (Spec (CommRingCat.of K))]
    (g : S.toScheme ⟶ X.toScheme) [g.IsOver (Spec (CommRingCat.of K))]

theorem moving_component
    (σ : B.carrier ⟶ S.toScheme) (hσ : σ ≫ p = 𝟙 B.carrier)
    (a : S.toScheme) (hne : g a ≠ g (σ (p a)))
    {I : Type} [Fintype I] (D : I → IntegralCurve K S.toScheme)
    (hcov : (⋃ i, Set.range (D i).ι.base) = p.base ⁻¹' {p a})
    (hconn : _root_.IsConnected (p.base ⁻¹' {p a})) :
    ∃ i, ¬ IsConstantMorphism ((D i).ι ≫ g) := by
  have hs : σ (p a) ∈ p.base ⁻¹' {p a} :=
    congrArg (fun f : B.carrier ⟶ B.carrier => f (p a)) hσ
  obtain ⟨i,hi⟩ := detects_motion hconn.2 (fun i => Set.range (D i).ι.base)
    (fun i => (D i).ι.isClosedEmbedding.isClosed_range) hcov g (a := a) (by rfl) hs hne
  refine ⟨i,fun ⟨x,hx⟩ => hi ⟨x,?_⟩⟩
  rintro _ ⟨z,rfl⟩
  exact hx z


end
end RationalCurves.EveryPoint
