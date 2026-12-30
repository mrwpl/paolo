import RationalCurves.ArtinianDegree

/-! Eventual sections of a closed subscheme of dimension at most zero. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

open AlgebraicGeometry.Intersection

abbrev cutModule {X : Scheme.{u}} (I : X.IdealSheafData) : X.Modules :=
  (Scheme.Modules.pushforward I.subschemeι).obj (SheafOfModules.unit I.subscheme.ringCatSheaf)

variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]

theorem small_push (hp : IsProjectiveOver K X) (T : X.Modules) [T.IsLineBundle] (ht : IsAmple T)
    (I : X.IdealSheafData) (hi : topologicalKrullDim I.subscheme ≤ 0) :
    sizes K T (cutModule I) = fixed (AlgebraicCycle.degree (k := K) (I.cycle 0)) := by
  have := ((isProjectiveOver_iff_isProper_and_isAmple K X).mp hp).1
  let i := I.subschemeι
  letI : I.subscheme.Over (Spec (CommRingCat.of K)) :=
    ⟨i ≫ (X ↘ Spec (CommRingCat.of K))⟩
  have : i.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
  have := properFieldScheme_isNoetherian (i ≫ (X ↘ Spec (CommRingCat.of K)))
  have hp' := IsProjectiveOver.of_isClosedImmersion i hp
  obtain ⟨s,hs⟩ := small_points hi
  rw [small_degree K I hi s hs]
  refine (sizes_push K i T (SheafOfModules.unit I.subscheme.ringCatSheaf)).trans ?_
  have hu : Scheme.Modules.IsCoherent (X := I.subscheme) (SheafOfModules.unit I.subscheme.ringCatSheaf) := by
    have h := coherent_unit (X := I.subscheme)
    rw [← unit_eq_tensorUnit] at h
    exact h
  exact zero_sum K hp' _ (IsAmple.pullback_of_isClosedImmersion i T ht)
    isClosed_univ (small_univ hi) s (fun x => iff_of_true (hs x) trivial)
    _ (Set.subset_univ _)

theorem sizes_cut_curve [IsIntegral X] [IsProper (X ↘ Spec (CommRingCat.of K))]
    (hp : IsProjectiveOver K X) (h : topologicalKrullDim X = 1)
    (T : X.Modules) [T.IsLineBundle] (ht : IsAmple T) (D : EffectiveCartierDivisor X)
    (hi : topologicalKrullDim D.idealSheaf.subscheme ≤ 0) :
    sizes K T (cutModule D.idealSheaf) =
      fixed (CurveDegree.deg (CurveDegree.asCurve K X) h.le D.lineBundle) := by
  rw [CurveDegree.effective h D]
  exact small_push K hp T ht _ hi

end
end RationalCurves.Positivity
