import RationalCurves.ExactDimensions

/-! A closed component contributes the same number of sections after
pushforward, including when one tensors by a line on the ambient space. -/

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

variable {Z : Scheme.{u}} [Z.Over (Spec (CommRingCat.of K))]
  (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of K))] (F : Z.Modules)

theorem count_push : count K ((Scheme.Modules.pushforward i).obj F) = count K F :=
  congrArg (Nat.cast : ℕ → ℤ)
    (sheafCohomologyClosedImmersionLinearEquiv (K := K) i F 0).finrank_eq.symm

theorem count_projection (L : X.Modules) :
    count K (Scheme.Modules.tensor ((Scheme.Modules.pushforward i).obj F) L) =
      count K (Scheme.Modules.tensor F ((Scheme.Modules.pullback i).obj L)) := by
  obtain ⟨e⟩ := nonempty_pushforward_tensor_pullback_iso_of_isClosedImmersion i F L
  exact (count_iso K e.symm).trans (count_push K i _)

theorem count_unit_projection (L : X.Modules) :
    count K (Scheme.Modules.tensor ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules)) L) =
      count K ((Scheme.Modules.pullback i).obj L) := by
  rw [count_projection K i]
  exact count_iso K (unitTensorLeftIso _)

theorem count_zero {G : X.Modules} (hG : IsZero G) : count K G = 0 := by
  have : Subsingleton Γ(G,⊤) := by
    refine ⟨fun s t => ?_⟩
    have e := hG.eq_of_src (𝟙 G) (0 : G ⟶ G)
    have hz (u : Γ(G,⊤)) : u = 0 := by
      change Scheme.Modules.Hom.app (𝟙 G) ⊤ u = 0
      rw [e]
      rfl
    exact (hz s).trans (hz t).symm
  have : Subsingleton (sheafCohomology X G 0) :=
    (sheafCohomologyZeroEquiv G).injective.subsingleton
  simp [count,Module.finrank_zero_of_subsingleton]

end
end RationalCurves.Positivity
