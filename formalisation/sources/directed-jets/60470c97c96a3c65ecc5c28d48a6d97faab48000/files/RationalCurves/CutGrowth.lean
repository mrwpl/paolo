import RationalCurves.CutDifferences

/-! Lifting through cuts over the same projective scheme. For dimension
one compute the leading terms by the degree of actual zero schemes. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable [IsIntegral X] (hp : IsProjectiveOver K X) (T H : X.Modules)
  [T.IsLineBundle] [H.IsLineBundle] (ht : IsAmple T)

include hp ht in
theorem cut_growth (b : ℤ) (d : ℕ)
    (hd : topologicalKrullDim X = ((d+1 : ℕ) : WithBot ℕ∞))
    (s : Γ(T,⊤)) (hs : s ≠ 0)
    (h : ∀ e : ℕ, e ≤ d → ∀ Y : Scheme.{u}, ∀ [Y.Over (Spec (CommRingCat.of K))],
      ∀ [IsIntegral Y], ∀ i : Y ⟶ X, ∀ [IsClosedImmersion i],
      ∀ [i.IsOver (Spec (CommRingCat.of K))], topologicalKrullDim Y = e →
        Estimate K ((Scheme.Modules.pullback i).obj T) ((Scheme.Modules.pullback i).obj H) b e) :
    Growth b d (diff (sizes K T (𝟙_ X.Modules))) (diff (cost K T H (𝟙_ X.Modules))) := by
  obtain ⟨D,⟨e⟩,hD⟩ := ample_cut K hp hd T ht s hs
  have := cut_coherent D.idealSheaf
  rw [diff_sizes K hp T ht D e, diff_cost K hp T H ht D e]
  exact (growth_induction K hp T H ht b d h _ ((cut_dimension D.idealSheaf).trans hD)).shifted

variable [IsProper (X ↘ Spec (CommRingCat.of K))] (hd : topologicalKrullDim X = 1)

include hp ht in
theorem cut_cost_degree (ha : IsAmple H) (s : Γ(H,⊤)) (hs : s ≠ 0) :
    cost K T H (𝟙_ X.Modules) =
      fixed (CurveDegree.deg (CurveDegree.asCurve K X) hd.le H) := by
  obtain ⟨D,⟨e⟩,hD⟩ := ample_cut K hp (d := 0) (by simpa using hd) H ha s hs
  rw [cost_on K hp T H ht D e, sizes_cut_curve K hp hd T ht D (by simpa using hD.le),
    CurveDegree.congr (CurveDegree.asCurve K X) hd.le _ H e]

include hp ht in
theorem first_degree (s : Γ(T,⊤)) (hs : s ≠ 0) :
    diff (sizes K T (𝟙_ X.Modules)) =
      fixed (CurveDegree.deg (CurveDegree.asCurve K X) hd.le T) := by
  obtain ⟨D,⟨e⟩,hD⟩ := ample_cut K hp (d := 0) (by simpa using hd) T ht s hs
  rw [diff_sizes K hp T ht D e, sizes_cut_curve K hp hd T ht D (by simpa using hD.le),
    CurveDegree.congr (CurveDegree.asCurve K X) hd.le _ T e,shift_fixed]

end
end RationalCurves.Positivity
