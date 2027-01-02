import RationalCurves.SmallerSupports
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualPullbackCommute

/-! Compute both sequences on an integral closed component using
the projection formula over the unchanged ground field. -/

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

variable {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of K))]
  (i : Y ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of K))]
  (T H : X.Modules) (F : Y.Modules)

theorem sizes_push :
    sizes K T ((Scheme.Modules.pushforward i).obj F) =
      sizes K ((Scheme.Modules.pullback i).obj T) F := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun n => (count_projection K i F (tensorPow T n)).trans
    (count_iso K (tensorCongrRightIso F (pullbackTensorPowIso i T n)))

theorem cost_push [H.IsLineBundle] :
    cost K T H ((Scheme.Modules.pushforward i).obj F) =
      cost K ((Scheme.Modules.pullback i).obj T) ((Scheme.Modules.pullback i).obj H) F := by
  obtain ⟨e⟩ := nonempty_pushforward_tensor_pullback_iso_of_isClosedImmersion i F (dual H)
  obtain ⟨u⟩ := dual_pullback i H
  rw [cost,cost,sizes_push K i T F,sizes_iso K T e.symm,sizes_push K i T,
    sizes_iso K _ (tensorCongrRightIso F u.symm)]

def Estimate (b : ℤ) (d : ℕ) : Prop :=
  Growth b d (sizes K T (𝟙_ X.Modules)) (cost K T H (𝟙_ X.Modules))

theorem estimate_push [H.IsLineBundle] {b : ℤ} {d : ℕ} (he :
    Estimate K ((Scheme.Modules.pullback i).obj T) ((Scheme.Modules.pullback i).obj H) b d) :
    Growth b d (sizes K T ((Scheme.Modules.pushforward i).obj (𝟙_ Y.Modules)))
      (cost K T H ((Scheme.Modules.pushforward i).obj (𝟙_ Y.Modules))) := by
  rw [sizes_push K i T,cost_push K i T H]
  exact he

end
end RationalCurves.Positivity
