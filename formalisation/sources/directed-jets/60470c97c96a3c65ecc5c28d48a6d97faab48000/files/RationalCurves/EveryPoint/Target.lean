import RationalCurves.DirectedBendAndBreak

/-! Revised version 13, lines 27–35. Every closed regular image point. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint

def Target : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] [Smooth (overField K X)]
    {V : X.Modules} [V.IsCoherent] (i : V ⟶ Tangent.fields (overField K X)) [Mono i]
    (C : SmoothProjectiveCurve K) (f : C.carrier ⟶ X),
    IsProjectiveOver K X →
    f ≫ overField K X = overField K C.carrier →
    (∃ a b, f a ≠ f b) →
    (cokernel i).IsTorsionFree →
    (Set.range f ∩ (Pfaffian.regular i : Set X)).Nonempty →
    (∃ d : ℤ, HasCurveModuleDegree
      (⟨C.carrier,overField K C.carrier⟩ : AlgebraicGeometry.Proj.SchemeOver K)
      ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (genericPoint X)))) d ∧
      0 < d) →
    (CharZero K ∨ IsIso i) →
    ∀ x : X, x ∈ Set.range f → x ∈ Pfaffian.regular i → IsClosed ({x} : Set X) →
      DirectedThrough i x

end EveryPoint
end
end RationalCurves
