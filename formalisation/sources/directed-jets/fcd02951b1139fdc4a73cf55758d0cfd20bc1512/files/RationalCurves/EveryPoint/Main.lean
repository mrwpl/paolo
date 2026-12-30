import RationalCurves.SmoothDimension
import RationalCurves.RegularMarkedPoint
import RationalCurves.TwistedEmbedding
import RationalCurves.EveryPoint.Cover
import RationalCurves.EveryPoint.SpecialPoint

/-! Revised version 13. A single polynomial family and marked surface
work for all closed regular points of the given curve image over K. -/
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


variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] [Smooth (overField K X)]
  {V : X.Modules} [V.IsCoherent] (i : V ⟶ Tangent.fields (overField K X)) [Mono i]
  (C : SmoothProjectiveCurve K) (f : C.carrier ⟶ X)

/-- Directed bend and break through every closed regular image point. -/
theorem directed_bend_and_break_every_regular_point (hX : IsProjectiveOver K X)
    (hf : f ≫ overField K X = overField K C.carrier)
    (_hn : ∃ a b, f a ≠ f b)
    (hs : (cokernel i).IsTorsionFree)
    (hreg : (Set.range f ∩ (Pfaffian.regular i : Set X)).Nonempty)
    (hpos : ∃ d : ℤ, HasCurveModuleDegree
      (⟨C.carrier,overField K C.carrier⟩ : AlgebraicGeometry.Proj.SchemeOver K)
      ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (genericPoint X)))) d ∧
      0 < d)
    (hc : CharZero K ∨ IsIso i) :
    ∀ x : X, x ∈ Set.range f → x ∈ Pfaffian.regular i → IsClosed ({x} : Set X) →
      DirectedThrough i x := by
  have : IsProper (overField K X) := IsProjectiveOver.isProper hX
  have : IsProper (overField K C.carrier) := IsProjectiveOver.isProper C.projective
  have : JacobsonSpace C.carrier := LocallyOfFiniteType.jacobsonSpace (overField K C.carrier)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hreg
  obtain ⟨c,hc₀,hx,hr⟩ := marked_point f a ha
  obtain ⟨D,hD,hd⟩ := hpos
  rw [← hr] at hD
  have := smooth_dimension (overField K X)
  obtain ⟨d⟩ := data_exists hX i
  obtain ⟨b,A,B,g,_,hsur,hg,h,Q,hQ⟩ :=
    d.covering_family C f (rankAtStalk (Omega (overField K X)) (genericPoint X))
      hc hs c hc₀ hx D hD hd hf
  have he : (g ≫ f) ≫ overField K X = overField K B.carrier := by
    rw [Category.assoc,hf,hg]
  intro x hm
  obtain ⟨y,hy⟩ := hm
  obtain ⟨t,rfl⟩ := hsur.1 y
  exact EveryPoint.every_fibre A B (g ≫ f) h Q hX hc he hQ x ⟨t,hy⟩

end
end RationalCurves
