import MiyaokaMori.Paper.S4Completion.SpecialFiberRationalConnected
import RationalCurves.EveryPoint.Ruled

/-! Apply the point blowup description to the fibre cycle, retaining
the positive coefficients and the actual support. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {K : Type u} [Field K] [IsAlgClosed K] {B : SmoothProjectiveCurve K}
    {S : SmoothProjectiveSurface K} (p : S.toScheme ⟶ B.carrier) [hp : Surjective p]

def FibreData : Prop :=
  ∀ y : B.carrier, IsClosed ({y} : Set B.carrier) →
    ∃ (I : Type) (_ : Fintype I) (e : I → ℕ)
        (D : I → IntegralCurve K S.toScheme), (∀ i, 0 < e i) ∧
      fiberCycle p hp y = ∑ i, (e i : ℤ) • (D i).fundamentalClass ∧
      (⋃ i, Set.range (D i).ι.base) = p.base ⁻¹' {y} ∧
      _root_.IsConnected (p.base ⁻¹' {y}) ∧
      (∀ i, (D i).IsSmoothRational)

theorem special_fibres (β : S.toScheme ⟶ (cylinder B).toScheme) (hβ : IsBlowupTower β)
    {U : (cylinder B).toScheme.Opens}
    (ha : IsBlowupTowerAvoiding β (U : Set (cylinder B).toScheme))
    (he : p = β ≫ baseMap B) : FibreData p :=
  special_fiber_rational_connected (trivialLine B) β hβ ha p he hp


end
end RationalCurves.EveryPoint
