import RationalCurves.SupportChain
import RationalCurves.GrowthReduction

/-! A smaller support contributes zero in both leading orders. -/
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

variable (T H : X.Modules)

theorem Growth.lower_lt {b : ℤ} {d e : ℕ} {u v : Tail}
    (h : Growth b e u v) (he : e < d) : iter d u = 0 ∧ iter (d-1) v = 0 := by
  change e+1 ≤ d at he
  induction d,he using Nat.le_induction with
  | base => exact h.lower
  | succ n hn ih =>
    constructor
    · rw [iter_succ,ih.1,map_zero]
    · rw [Nat.add_sub_cancel]
      rw [show iter n v = diff (iter (n-1) v) by
        have ht : n = n-1+1 := by omega
        conv => lhs; rw [ht]
        exact iter_succ _ _,ih.2,map_zero]

theorem lower_of_induction [IsNoetherian X] [T.IsLineBundle] [H.IsLineBundle]
    (b : ℤ) (d : ℕ) (G : X.Modules) [G.IsCoherent]
    (hd : topologicalKrullDim G.support ≤ (d : WithBot ℕ∞)) (hG : Below d G)
    (h : ∀ e : ℕ, e < d → topologicalKrullDim G.support = e →
      Growth b e (sizes K T G) (cost K T H G)) : Lower K T H d G := by
  rcases G.support.eq_empty_or_nonempty with he|hne
  · have hz := MiyaokaMori.CoherentDevissage.isZero_of_support_eq_empty _ he
    unfold Lower
    rw [sizes_zero K T G hz,cost_zero K T H G hz,map_zero,map_zero]
    trivial
  obtain ⟨e,he,hep⟩ := finite_support_dim hne hd
  have ht : e < d := lt_of_le_of_ne he fun h' => by
    obtain ⟨x,hx,hx'⟩ := dimension_point (isClosed_support_of_isCoherent G) hep
    exact hG x hx (h' ▸ hx')
  exact (h _ ht hep).lower_lt ht

end
end RationalCurves.Positivity
