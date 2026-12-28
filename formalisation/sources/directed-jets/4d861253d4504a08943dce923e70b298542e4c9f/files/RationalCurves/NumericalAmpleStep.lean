import RationalCurves.DropOnePole

/-! Numerical criterion for subtracting one ample pole. These tests
use integral closed curves over the original field. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600


variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]

theorem scheme_dimension (hp : IsProjectiveOver K X) :
    topologicalKrullDim X = (X.dimension : WithBot ℕ∞) :=
  X.topologicalKrullDim_eq_dimension (topologicalKrullDim_ne_top_of_isProperOver X (k := K)
    ((isProjectiveOver_iff_isProper_and_isAmple K X).mp hp).1)

theorem drop_ample (hp : IsProjectiveOver K X) (A T H : X.Modules)
    [A.IsLineBundle] [T.IsLineBundle] [H.IsLineBundle]
    (ht : IsAmple T) (hh : IsAmple H) (e : Scheme.Modules.tensor A H ≅ T)
    (b : ℤ) (hb : (X.dimension : ℤ) < b) (w : Tests K T H b) : IsAmple A := by
  have := ((isProjectiveOver_iff_isProper_and_isAmple K X).mp hp).1
  have := Intersection.properFieldScheme_isNoetherian (X ↘ Spec (CommRingCat.of K))
  let P : Scheme.{u} → Prop := fun Y =>
    ∀ [Y.Over (Spec (CommRingCat.of K))], IsProjectiveOver K Y →
    ∀ A T H : Y.Modules, ∀ [A.IsLineBundle] [T.IsLineBundle] [H.IsLineBundle],
      IsAmple T → IsAmple H → (Scheme.Modules.tensor A H ≅ T) →
      (Y.dimension : ℤ) < b → Tests K T H b → IsAmple A
  suffices h : P X from h hp A T H ht hh e hb w
  refine induction_integral P ?_ X
  intro Y _ ih _ hy L U V _ _ _ hu hv d hb' w'
  have := ((isProjectiveOver_iff_isProper_and_isAmple K Y).mp hy).1
  have := Intersection.properFieldScheme_isNoetherian (Y ↘ Spec (CommRingCat.of K))
  refine ample_pole K hy Y.dimension (scheme_dimension K hy) L U V hu hv d b hb' w' ?_
  intro y h
  let i := Y.pointClosureι y
  letI : (Y.pointClosure y).Over (Spec (CommRingCat.of K)) :=
    ⟨i ≫ (Y ↘ Spec (CommRingCat.of K))⟩
  have : i.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
  have hz := IsProjectiveOver.of_isClosedImmersion i hy
  have hdim : (Y.pointClosure y).dimension ≤ Y.dimension := by
    have he : topologicalKrullDim (Y.pointClosure y) ≤ topologicalKrullDim Y :=
      i.isClosedEmbedding.isInducing.topologicalKrullDim_le
    rw [scheme_dimension K hz,scheme_dimension K hy] at he
    exact_mod_cast he
  obtain ⟨g⟩ := Tests.restrict d i
  exact ih y h hz _ _ _ (IsAmple.pullback_of_isClosedImmersion i U hu)
    (IsAmple.pullback_of_isClosedImmersion i V hv) g (by omega) (w'.pull i)

end
end RationalCurves.Positivity
