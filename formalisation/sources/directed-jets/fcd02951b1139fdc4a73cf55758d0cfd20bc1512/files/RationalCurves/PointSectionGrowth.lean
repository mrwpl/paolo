import RationalCurves.ProjectiveScalars
import MiyaokaMori.AlgebraicGeometry.Morphisms.ProjectiveOfClosedSubscheme

/-! All tensor powers restrict to lines on a point. Both counts
are one, independently of n, so the cost is zero. -/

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

variable [IsAlgClosed K]

theorem sizes_closed_point [IsNoetherian X] (hp : IsProjectiveOver K X) (T : X.Modules) [T.IsLineBundle]
    (x : X) (hx : topologicalKrullDim (closure {x} : Set X) = ((0 : ℕ) : WithBot ℕ∞)) :
    sizes K T (pointClosureUnitPushforward x) = fixed 1 := by
  let i := X.pointClosureι x
  letI : (X.pointClosure x).Over (Spec (CommRingCat.of K)) := ⟨i ≫ (X ↘ Spec (CommRingCat.of K))⟩
  have : i.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
  have hd : topologicalKrullDim (X.pointClosure x) = 0 := closure_dim hx
  have hp' := IsProjectiveOver.of_isClosedImmersion i hp
  refine (sizes_push K i T (SheafOfModules.unit (X.pointClosure x).ringCatSheaf)).trans ?_
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun n => count_point K hp' hd
    (Scheme.Modules.tensor (SheafOfModules.unit (X.pointClosure x).ringCatSheaf)
      (tensorPow ((Scheme.Modules.pullback i).obj T) n))

variable [IsIntegral X] (hp : IsProjectiveOver K X)
  (hd : topologicalKrullDim X = 0) (T H : X.Modules) [T.IsLineBundle] [H.IsLineBundle]

include hp hd in
theorem sizes_point (M : X.Modules) [M.IsLineBundle] :
    sizes K T M = fixed 1 := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun n =>
    count_point K hp hd (Scheme.Modules.tensor M (tensorPow T n))

include hp hd in
theorem estimate_point (b : ℤ) : Estimate K T H b 0 := by
  have h₁ := sizes_point K hp hd T (SheafOfModules.unit X.ringCatSheaf)
  have h₂ := sizes_point K hp hd T
    (Scheme.Modules.tensor (SheafOfModules.unit X.ringCatSheaf) (dual H))
  change Growth b 0 (sizes K T (SheafOfModules.unit X.ringCatSheaf))
    (cost K T H (SheafOfModules.unit X.ringCatSheaf))
  unfold cost
  rw [h₁,h₂,sub_self]
  exact ⟨1,0,rfl,rfl,one_pos,le_rfl,by simp,fun _ => rfl⟩

end
end RationalCurves.Positivity
