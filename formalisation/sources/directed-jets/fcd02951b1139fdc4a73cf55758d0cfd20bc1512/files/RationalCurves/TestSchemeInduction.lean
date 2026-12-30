import RationalCurves.ClosedSectionGrowth
import MiyaokaMori.AlgebraicGeometry.Varieties.Dimension.PointClosureKrullDim

/-! Reduction in all dimensions up to a bound on a fixed projective scheme.
This also handles reducible, nonreduced and embedded parts of the cuts. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open scoped AlgebraicGeometry
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]

variable [IsNoetherian X] (hp : IsProjectiveOver K X) (T H : X.Modules)
  [T.IsLineBundle] [H.IsLineBundle] (ht : IsAmple T)

theorem closure_dim {x : X} {e : ℕ} (hx : topologicalKrullDim (closure {x} : Set X) = e) :
    topologicalKrullDim (X.pointClosure x) = e := by
  apply Scheme.topologicalKrullDim_pointClosure
  rw [← Intersection.pointClosureDimension_eq_topologicalKrullDim_closure] at hx
  exact WithBot.coe_injective hx

include hp ht in
theorem growth_induction (b : ℤ) (d : ℕ)
    (h : ∀ e : ℕ, e ≤ d → ∀ Y : Scheme.{u}, ∀ [Y.Over (Spec (CommRingCat.of K))],
      ∀ [IsIntegral Y], ∀ i : Y ⟶ X, ∀ [IsClosedImmersion i],
      ∀ [i.IsOver (Spec (CommRingCat.of K))], topologicalKrullDim Y = e →
        Estimate K ((Scheme.Modules.pullback i).obj T) ((Scheme.Modules.pullback i).obj H) b e)
    (F : X.Modules) [F.IsCoherent] (hd : topologicalKrullDim F.support = d) :
    Growth b d (sizes K T F) (cost K T H F) := by
  induction d using Nat.strong_induction_on generalizing F with
  | h d ih =>
    refine growth_from_components K hp T H ht b d F hd.le
      (dimension_point (isClosed_support_of_isCoherent F) hd) ?_ ?_
    · intro G hG hg hl
      refine lower_of_induction K T H b d G ((topologicalKrullDim_mono hg).trans hd.le) hl ?_
      intro e he hge
      exact ih e he (fun j hj => h j (hj.trans he.le)) G hge
    · intro x _ hx
      let i := X.pointClosureι x
      letI : (X.pointClosure x).Over (Spec (CommRingCat.of K)) :=
        ⟨i ≫ (X ↘ Spec (CommRingCat.of K))⟩
      have : i.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
      exact estimate_push K i T H (h d le_rfl _ i (closure_dim hx))

end
end RationalCurves.Positivity
