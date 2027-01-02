import RationalCurves.CurveFromPositivity

/-! Lüroth on the actual function field and the specified point of the proper image. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}


variable (A : d.Chart n r) [IsProper (overField K X)]

local instance filled (Y : Scheme.{u}) [Nonempty Y] :
    Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y,trivial⟩⟩

theorem luroth_image_expanded (b : ℕ) (x : X) (h : A.Through b x) :
    ∃ T : A.Parametrization, T.b = b ∧
      (∃ e : T.curve.carrier.functionField ≃+* RatFunc K, ∀ a : K,
        e (T.curve.carrier.germToFunctionField ⊤
          (fieldOn K (⊤ : T.curve.carrier.Opens) a)) = algebraMap K (RatFunc K) a) ∧
      ∃ y, T.curve.ι y = x :=
  A.through_rational b x h

#check luroth_image_expanded
#check Chart.Parametrization.rational
#check luroth
#print axioms Extension.luroth
#print axioms Cone.Data.Chart.IsRational
#print axioms Cone.Data.Chart.Parametrization.rational
#print axioms Cone.Data.Chart.through_rational
#print axioms luroth_image_expanded
end
end RationalCurves
