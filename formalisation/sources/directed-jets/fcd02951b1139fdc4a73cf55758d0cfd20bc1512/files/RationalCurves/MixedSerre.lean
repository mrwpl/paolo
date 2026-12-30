import RationalCurves.TwoAxisSerre
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.Stacks01pu
import MiyaokaMori.AlgebraicGeometry.Chow.Degree.ZeroCycleDegree

/-! Serre vanishing for a coherent sheaf and two ample lines when
the sum of exponents tends to infinity. In the application to the
curve criterion we also need the version with ampleness only on
the reduced integral closed subschemes in the support. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

open AlgebraicGeometry.Intersection
variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
    [IsProper f] (A B F : X.Modules) [A.IsLineBundle] [B.IsLineBundle] [F.IsCoherent]

include f in
theorem mixed_integral [IsIntegral X] (hA : IsAmple A) (hB : IsAmple B) :
    Mixed A B F := by
  have := properFieldScheme_isNoetherian f
  let P : Scheme.{u} → Prop := fun Y =>
    ∀ g : Y ⟶ Spec (CommRingCat.of K), ∀ [IsProper g],
      ∀ A B F : Y.Modules, ∀ [A.IsLineBundle] [B.IsLineBundle] [F.IsCoherent],
        IsAmple A → IsAmple B → Mixed A B F
  suffices main : P X from main f A B F hA hB
  refine induction_integral P ?_ X
  intro Y _ ih g _ L M G _ _ _ hL hM
  have := properFieldScheme_isNoetherian g
  apply sum_threshold (fun a b => Acyclic (twist L M G a b))
    (row_serre g L M G hM) (col_serre g L M G hL)
  apply raise_left L M G (genericPoint Y) hL
  intro y hy D hD
  let i := Y.pointClosureι y
  exact ih y hy (i ≫ g) _ _ D
    (IsAmple.pullback_of_isClosedImmersion i L hL)
    (IsAmple.pullback_of_isClosedImmersion i M hM)

include f in
theorem mixed_on_support
    (h : ∀ x ∈ F.support, IsAmple ((Scheme.Modules.pullback (X.pointClosureι x)).obj A) ∧
      IsAmple ((Scheme.Modules.pullback (X.pointClosureι x)).obj B)) :
    Mixed A B F := by
  have := properFieldScheme_isNoetherian f
  apply mixed_support A B F.support F Set.Subset.rfl
  intro x hx G hG
  exact mixed_integral (X.pointClosureι x ≫ f) _ _ G (h x hx).1 (h x hx).2

include f in
theorem mixed_serre (hA : IsAmple A) (hB : IsAmple B) :
    Mixed A B F := by
  apply mixed_on_support f
  intro x _
  exact ⟨IsAmple.pullback_of_isClosedImmersion _ _ hA,
    IsAmple.pullback_of_isClosedImmersion _ _ hB⟩

end
end RationalCurves.Positivity
