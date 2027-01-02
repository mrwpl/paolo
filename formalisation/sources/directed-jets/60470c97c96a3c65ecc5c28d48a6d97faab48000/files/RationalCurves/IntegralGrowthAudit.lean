import RationalCurves.IntegralSectionGrowth

/-! The needed inequality expressed just in terms of ordinary H⁰ counts and
all closed curves over the base field. No ampleness of the difference is assumed. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

theorem strict_growth_expanded (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]
    (hp : IsProjectiveOver K X) (d : ℕ) (hd : topologicalKrullDim X = d)
    (T H : X.Modules) [T.IsLineBundle] [H.IsLineBundle] (ht : IsAmple T) (ha : IsAmple H)
    (ft : ∀ x : X, ∃ s : Γ(T,⊤), x ∈ T.nonvanishingLocus s)
    (fa : ∀ x : X, ∃ s : Γ(H,⊤), x ∈ H.nonvanishingLocus s)
    (b : ℤ) (hb : (d:ℤ) < b)
    (w : ∀ Y : Scheme.{u}, ∀ [Y.Over (Spec (CommRingCat.of K))],
      ∀ [IsIntegral Y] [IsNoetherian Y] [IsProper (Y ↘ Spec (CommRingCat.of K))],
      ∀ i : Y ⟶ X, ∀ [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of K))],
      ∀ hY : topologicalKrullDim Y = 1,
        b * CurveDegree.deg (CurveDegree.asCurve K Y) hY.le ((Scheme.Modules.pullback i).obj H) ≤
        CurveDegree.deg (CurveDegree.asCurve K Y) hY.le ((Scheme.Modules.pullback i).obj T)) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((n:ℤ)+1)*(count K (Scheme.Modules.tensor (𝟙_ X.Modules) (tensorPow T n)) -
        count K (Scheme.Modules.tensor (Scheme.Modules.tensor (𝟙_ X.Modules) (dual H)) (tensorPow T n))) <
      count K (Scheme.Modules.tensor (𝟙_ X.Modules) (tensorPow T n)) :=
  positive_tail (fun n => count K (Scheme.Modules.tensor (𝟙_ X.Modules) (tensorPow T n)))
    (fun n => count K (Scheme.Modules.tensor (𝟙_ X.Modules) (tensorPow T n)) -
      count K (Scheme.Modules.tensor (Scheme.Modules.tensor (𝟙_ X.Modules) (dual H)) (tensorPow T n)))
    (growth_on_integral K d X hp hd T H ht ha ft fa (b := b) w) hb

#check strict_growth_expanded
#check Positivity.estimate_curve
#check Positivity.growth_on_integral
#print axioms Positivity.estimate_curve
#print axioms Positivity.Free
#print axioms Positivity.Free.pull
#print axioms Positivity.Free.section
#print axioms Positivity.Free.pow
#print axioms Positivity.ample_free
#print axioms Positivity.Tests
#print axioms Positivity.Tests.pull
#print axioms Positivity.Tests.self
#print axioms Positivity.growth_on_integral
#print axioms strict_growth_expanded
end
end RationalCurves
