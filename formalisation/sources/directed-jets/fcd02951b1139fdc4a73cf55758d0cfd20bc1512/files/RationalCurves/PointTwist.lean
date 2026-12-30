import RationalCurves.PointPresentation

/-! The line bundle O(c) for a closed point on our curve has degree one. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves.Point
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K) (c : C.carrier)

def line : C.carrier.Modules := (CartierDivisor.lineBundle (Divisor.ofPoint (C := C) c)).toModules

instance : (line C c).IsLineBundle :=
  LineBundle.toModules_isLineBundle _

theorem degree [IsAlgClosed K] (hc : IsClosed ({c} : Set C.carrier)) :
    HasCurveModuleDegree (⟨C.carrier, C.carrier ↘ Spec (CommRingCat.of K)⟩ :
      AlgebraicGeometry.Proj.SchemeOver K) (line C c) 1 := by
  have e := degree_cartier C (Divisor.ofPoint (C := C) c)
  rw [Divisor.ofPoint_degree (C := C) c hc] at e
  exact e

end
end RationalCurves.Point
