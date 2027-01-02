import RationalCurves.CutGrowth
import RationalCurves.TwistOnCurve
import MiyaokaMori.AlgebraicGeometry.Morphisms.ProjectiveOfClosedSubscheme

/-! On integral projective curves the leading inequality is precisely
the inequality between the line degrees. -/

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
variable [IsIntegral X] [IsProper (X ↘ Spec (CommRingCat.of K))]
  (hp : IsProjectiveOver K X) (T H : X.Modules) [T.IsLineBundle] [H.IsLineBundle]
  (ht : IsAmple T) (ha : IsAmple H) (hd : topologicalKrullDim X = 1)

include hp ht ha in
theorem estimate_curve (s : Γ(T,⊤)) (hs : s ≠ 0) (t : Γ(H,⊤)) (hu : t ≠ 0)
    (b : ℤ) (hb : b * CurveDegree.deg (CurveDegree.asCurve K X) hd.le H ≤
      CurveDegree.deg (CurveDegree.asCurve K X) hd.le T) : Estimate K T H b 1 := by
  have g := cut_growth K hp T H ht b 0 (by simpa using hd) s hs (by
    intro e he Y _ _ i _ _ hY
    obtain rfl := Nat.eq_zero_of_le_zero he
    exact estimate_point K (IsProjectiveOver.of_isClosedImmersion i hp) (by simpa using hY) _ _ b)
  obtain ⟨a,c,h₁,_,hpos,_⟩ := g
  rw [iter_zero, first_degree K hp T ht hd s hs] at h₁
  have e : CurveDegree.deg (CurveDegree.asCurve K X) hd.le T = a := Filter.Germ.const_inj.mp h₁
  refine ⟨CurveDegree.deg (CurveDegree.asCurve K X) hd.le T,CurveDegree.deg (CurveDegree.asCurve K X) hd.le H,?_,?_,(by rw [e]; exact hpos),CurveDegree.ample (CurveDegree.asCurve K X) hd.le H ha,hb,by simp⟩
  · exact first_degree K hp T ht hd s hs
  · exact cut_cost_degree K hp T H ht hd ha t hu

end
end RationalCurves.Positivity
