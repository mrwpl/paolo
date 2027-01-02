import RationalCurves.FreePoleSystems

/-! Uniform control on all original-field integral closed curves gives the
desired comparison of global section counts. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

open CurveDegree
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  (T H : X.Modules) [T.IsLineBundle] [H.IsLineBundle]

def Tests (b : ℤ) : Prop :=
  ∀ Y : Scheme.{u}, ∀ [Y.Over (Spec (CommRingCat.of K))],
    ∀ [IsIntegral Y] [IsNoetherian Y] [IsProper (Y ↘ Spec (CommRingCat.of K))],
    ∀ i : Y ⟶ X, ∀ [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of K))],
    ∀ hY : topologicalKrullDim Y = 1,
      b * along (asCurve K Y) hY.le i H ≤ along (asCurve K Y) hY.le i T

variable {K T H} {b : ℤ}

theorem Tests.pull (h : Tests K T H b) {Y : Scheme.{u}}
    [Y.Over (Spec (CommRingCat.of K))] (i : Y ⟶ X)
    [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of K))] :
    Tests K ((Scheme.Modules.pullback i).obj T) ((Scheme.Modules.pullback i).obj H) b := by
  intro Z _ _ _ _ j _ _ hd
  rw [along_comp,along_comp]
  exact h Z (j ≫ i) hd

theorem Tests.self (h : Tests K T H b) [IsIntegral X] [IsNoetherian X]
    [IsProper (X ↘ Spec (CommRingCat.of K))] (hd : topologicalKrullDim X = 1) :
    b * deg (asCurve K X) hd.le H ≤ deg (asCurve K X) hd.le T := by
  have q := h X (𝟙 X) hd
  unfold along at q
  rwa [CurveDegree.congr (asCurve K X) hd.le ((Scheme.Modules.pullback (𝟙 X)).obj H) H ((pullbackId X).app H),
    CurveDegree.congr (asCurve K X) hd.le ((Scheme.Modules.pullback (𝟙 X)).obj T) T ((pullbackId X).app T)] at q

variable (K) [IsAlgClosed K]

theorem growth_on_integral (d : ℕ) :
    ∀ X : Scheme.{u}, ∀ [X.Over (Spec (CommRingCat.of K))], ∀ [IsIntegral X],
    IsProjectiveOver K X → topologicalKrullDim X = d →
    ∀ T H : X.Modules, ∀ [T.IsLineBundle] [H.IsLineBundle],
    IsAmple T → IsAmple H → Free T → Free H → Tests K T H b → Estimate K T H b d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro X _ _ hp hd T H _ _ ht ha ft fa w
    have := ((isProjectiveOver_iff_isProper_and_isAmple K X).mp hp).1
    have := Intersection.properFieldScheme_isNoetherian (X ↘ Spec (CommRingCat.of K))
    obtain ⟨s,hs⟩ := ft.section
    obtain ⟨t,hu⟩ := fa.section
    cases d with
    | zero => exact estimate_point K hp (by simpa using hd) T H b
    | succ d =>
      by_cases e : d = 0
      · subst d
        have hx : topologicalKrullDim X = 1 := by simpa using hd
        exact estimate_curve K hp T H ht ha hx s hs t hu b (w.self hx)
      apply Growth.lift (Nat.pos_of_ne_zero e)
      refine cut_growth K hp T H ht b d hd s hs ?_
      intro m hm Y _ _ i _ _ hy
      exact ih m (Nat.lt_succ_of_le hm) Y (IsProjectiveOver.of_isClosedImmersion i hp) hy _ _
        (IsAmple.pullback_of_isClosedImmersion i T ht)
        (IsAmple.pullback_of_isClosedImmersion i H ha) (ft.pull i) (fa.pull i) (w.pull i)

end
end RationalCurves.Positivity
