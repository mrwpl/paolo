import RationalCurves.EveryPoint.Intrinsic
import RationalCurves.EveryPoint.VerticalFibre

/-! Rationality and intrinsic tangency of the component image
through the specified point. -/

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
open Data.Chart

variable {K : Type u} [Field K] [IsAlgClosed K]
    {S : SmoothProjectiveSurface K} {B : SmoothProjectiveCurve K}
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]
    [Smooth (overField K X)] [IsProper (overField K X)]
    {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
    [V.IsCoherent] [Mono i] {d : Data i} {n r b : ℕ}
    (A : d.Chart n r)
    (p : S.toScheme ⟶ B.carrier) [IsDominant p]
    (g : S.toScheme ⟶ X)

theorem directed_component
    (hp : p ≫ overField K B.carrier = overField K S.toScheme)
    (hg : g ≫ overField K X = overField K S.toScheme)
    (hc : CharZero K ∨ IsIso i)
    {α : Γ(X,A.c.base) →+* B.carrier.functionField}
    (Q : Fin (d.N+1) → Polynomial B.carrier.functionField)
    (hQ : A.ExtendedSolution (constantsAt K B.carrier) α b Q)
    (hpt : A.PolynomialPoint p Q (genericTest S.toScheme ≫ g))
    (C : IntegralCurve K S.toScheme) (hC : C.IsSmoothRational)
    (hclosed : IsClosed ({p (C.ι (genericPoint C.carrier))} : Set B.carrier))
    (hn : ¬ IsConstantMorphism (C.ι ≫ g))
    (x : X) (hx : x ∈ Pfaffian.regular i) (hm : x ∈ Set.range (C.ι ≫ g)) :
    DirectedThrough i x := by
  have ha : (C.ι ≫ g) ≫ overField K X = overField K C.carrier := by
    rw [Category.assoc,hg]; rfl
  obtain ⟨Z,π,hπ,e,hK⟩ := component_image C _ ha hn
  have hz := image_rational C Z hC π hK
  refine ⟨Z,hz,image_direction i C Z hz π hK _ e x hx hm hc ?_,?_⟩
  · intro h U hU h'
    exact on_component (B := B) (S := S) A p g hp hg Q hQ hpt C hC hclosed hU h'
  · rw [← e] at hm
    obtain ⟨y,hy⟩ := hm
    exact ⟨π y,hy⟩

end EveryPoint
end
end RationalCurves
