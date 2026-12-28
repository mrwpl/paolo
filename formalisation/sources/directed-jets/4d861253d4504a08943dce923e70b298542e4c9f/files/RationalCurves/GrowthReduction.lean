import RationalCurves.AdditiveGrowth

/-! Recover the strict leading estimate for an arbitrary coherent
sheaf once it holds for the reduced components of its support. -/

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

def Lower (T H : X.Modules) (d : ℕ) (F : X.Modules) : Prop :=
  iter d (sizes K T F) = 0 ∧ iter (d-1) (cost K T H F) = 0

include hp ht in
theorem growth_from_components (b : ℤ) (d : ℕ) (F : X.Modules) [F.IsCoherent]
    (hd : topologicalKrullDim F.support ≤ (d : WithBot ℕ∞))
    (hx : ∃ x ∈ F.support, topologicalKrullDim (closure {x} : Set X) = d)
    (hl : ∀ G : X.Modules, G.IsCoherent → G.support ⊆ F.support →
      Below d G → Lower K T H d G)
    (h : ∀ x ∈ F.support, topologicalKrullDim (closure {x} : Set X) = d →
      Growth b d (sizes K T (pointClosureUnitPushforward x))
        (cost K T H (pointClosureUnitPushforward x))) :
    Growth b d (sizes K T F) (cost K T H F) := by
  classical
  have hc := isClosed_support_of_isCoherent F
  let s := (finite_setOf_dim_closure_eq hc hd).toFinset
  have hs : ∀ x, x ∈ s ↔ x ∈ F.support ∧ topologicalKrullDim (closure {x} : Set X) = d :=
    fun x => Set.Finite.mem_toFinset _
  have hn : s.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := hx
    exact ⟨x,(hs x).mpr ⟨hx,hx'⟩⟩
  let u := fun G => iter d (sizes K T G)
  let v := fun G => iter (d-1) (cost K T H G)
  have hu : Adds F.support u := by
    intro S hS h₁ h₂ _ _ _ _
    unfold u
    rw [sizes_add K hp T ht hS,map_add]
  have hv : Adds F.support v := by
    intro S hS h₁ h₂ _ _ _ _
    unfold v
    rw [cost_add K hp T H ht hS,map_add]
  change Leader b d (u F) (v F)
  rw [component_sum hc hd s hs u hu (fun G hG hi he => (hl G hG hi he).1) F le_rfl,
      component_sum hc hd s hs v hv (fun G hG hi he => (hl G hG hi he).2) F le_rfl]
  apply Leader.sum hn
  intro x hz
  obtain ⟨hx,hx'⟩ := (hs x).mp hz
  exact Leader.scale (h x hx hx') (mult_pos hc hd le_rfl hx' hx)

end
end RationalCurves.Positivity
