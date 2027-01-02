import RationalCurves.ReducedImageOpen
import RationalCurves.SmoothDimension
import RationalCurves.RegularMarkedPoint

/-! The dimension and marked point are consequences. Use an open of the integral scheme image for the final conclusion. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {X S C : Scheme.{u}} [IsIntegral X] [IsIntegral C] [JacobsonSpace C]

theorem intrinsic_input_expanded (p : X ⟶ S) [Smooth p]
    {V : X.Modules} {i : V ⟶ dualSheaf (Omega p)}
    (f : C ⟶ X) [IsProper f] (ha : f (genericPoint C) ∈ regular i)
    (P : X → Prop) (W : X.Opens) (hne : ∃ c, f c ∈ W)
    (h : ∀ x ∈ W, x ∈ Set.range f → IsClosed ({x} : Set X) → P x) :
    (∃ n : ℕ, SmoothOfRelativeDimension n p) ∧
    (∃ c : C, IsClosed ({c} : Set C) ∧ f c ∈ regular i ∧
      rankAtStalk V (f c) = rankAtStalk V (genericPoint X)) ∧
    IsIntegral f.image ∧ ∃ U : f.image.Opens, Nonempty U ∧
      ∀ x ∈ U, IsClosed ({x} : Set f.image) → P (f.imageι x) :=
  ⟨⟨_,smooth_dimension p⟩,marked_point f _ ha,reduced_open f P W hne h⟩

#check intrinsic_input_expanded
#check smooth_dimension
#check marked_point
#check reduced_open
#print axioms smooth_dimension
#print axioms marked_point
#print axioms reduced_open
#print axioms intrinsic_input_expanded
end
end RationalCurves
