import RationalCurves.AmpleDirectImages

/-! Independent fibre and direct image statements over a closed
point of a smooth projective curve. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Filter
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3900

theorem ample_generation_expanded {K : Type u} [Field K] (C : SmoothProjectiveCurve K)
    {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ C.carrier) [Surjective p]
    (g : Y ⟶ Spec (CommRingCat.of K)) [IsProper g]
    (c : C.carrier) (hc : IsClosed ({c} : Set C.carrier)) (L : Y.Modules) [L.IsLineBundle]
    (h : IsAmple L) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Y.Modules) (B : C.carrier.Modules),
      M.IsLineBundle → B.IsLineBundle →
      (Scheme.Modules.tensor M ((Scheme.Modules.pullback p).obj B) ≅ tensorPow L n) →
      let N := Scheme.Modules.tensor ((pushforward p).obj M) B
      N.IsFiniteType → Submodule.span (C.carrier.presheaf.stalk c)
        (Set.range (N.presheaf.germ ⊤ c trivial)) = ⊤ := by
  have := Point.invertible C c hc
  exact Fibre.generation_twist p g c hc (Point.proper_point C c hc) L h

#check Fibre.serre
#check Fibre.generates
#check Fibre.projection
#check ample_generation_expanded
#print axioms ample_generation_expanded
#print axioms Fibre.extend
#print axioms Fibre.difference
#print axioms Fibre.generates
#print axioms Fibre.serre
#print axioms Fibre.generated
#print axioms Fibre.transport
#print axioms Fibre.adjusted
#print axioms Fibre.projection
#print axioms Fibre.generation_twist
end
end RationalCurves
