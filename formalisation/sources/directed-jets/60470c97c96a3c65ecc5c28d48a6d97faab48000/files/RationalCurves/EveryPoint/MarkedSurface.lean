import RationalCurves.EveryPoint.Mobile
import RationalCurves.EveryPoint.ParameterAtZero

/-! The marked rational map of the manuscript on the projective
completion of the trivial line over the finite cover. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
set_option maxRecDepth 4500

open AffinePoint EveryPoint
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r b : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

    (B : SmoothProjectiveCurve K) (f : B.carrier ⟶ X)
    (h : f (genericPoint B.carrier) ∈ A.c.base)
    (Q : Fin (d.N+1) → Polynomial B.carrier.functionField)

instance cylinder_onto : Surjective (baseMap B) := by
  constructor
  intro y
  exact ⟨zeroMark B y, congrArg (fun t : B.carrier ⟶ B.carrier => t y)
    (zeroMark_baseMap B)⟩

theorem marked_surface
    (hf : f ≫ overField K X = overField K B.carrier)
    (hQ : A.ExtendedSolution (constantsAt K B.carrier) (atGeneric f A.c.base h) b Q) :
    ∃ (φ : (cylinder B).toScheme.PartialMap X) (_ : φ.IsOver (Spec (CommRingCat.of K)))
      (hx : zeroMark B (genericPoint B.carrier) ∈ φ.domain),
      Spec.map ((zeroMark B).stalkMap (genericPoint B.carrier)) ≫ φ.fromSpecStalkOfMem hx =
        genericTest B.carrier ≫ f ∧
      φ.fromFunctionField ≠ genericTest (cylinder B).toScheme ≫ baseMap B ≫ f ∧
      A.PolynomialPoint (baseMap B) Q φ.fromFunctionField := by
  obtain ⟨t,ht,h₀⟩ := marked_variable B
  exact A.moving_family (zeroMark B) (baseMap B) (zeroMark_baseMap B)
    f h Q (baseMap_over B) hf hQ t ht h₀

end Data.Chart
end
end RationalCurves.Cone
