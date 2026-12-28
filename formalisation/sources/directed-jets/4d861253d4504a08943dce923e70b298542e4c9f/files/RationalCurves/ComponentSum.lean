import RationalCurves.IntegralContribution

/-! The leading contribution of a coherent sheaf is the sum of
the contributions of the reduced components with stalk lengths. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open TopologicalSpace Topology MiyaokaMori.CoherentDevissage
open scoped AlgebraicGeometry

variable {X : Scheme.{u}} [IsNoetherian X] {T : Set X} {d : ℕ} {B : Type*} [AddCommGroup B]

theorem component_sum (hT : IsClosed T) (hd : topologicalKrullDim T ≤ (d : WithBot ℕ∞))
    (s : Finset X) (hs : ∀ x, x ∈ s ↔ x ∈ T ∧ topologicalKrullDim (closure {x} : Set X) = d)
    (v : X.Modules → B) (ha : Adds T v)
    (hl : ∀ F : X.Modules, F.IsCoherent → F.support ⊆ T → Below d F → v F = 0)
    (F : X.Modules) [F.IsCoherent] (hF : F.support ⊆ T) :
    v F = ∑ x ∈ s, mult F x • v (pointClosureUnitPushforward x) := by
  classical
  let w := fun G : X.Modules => ∑ x ∈ s, mult G x • v (pointClosureUnitPushforward x)
  have hw : Adds T w := by
    intro S hS h₁ h₂ h₃ t₁ t₂ t₃
    unfold w
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [mult_add_of_shortExact S hS hT hd t₁ t₃ ((hs x).mp hx).2,add_smul]
  have sub : Adds T (fun G => v G - w G) := by
    intro S hS h₁ h₂ h₃ t₁ t₂ t₃
    dsimp only
    rw [ha S hS h₁ h₂ h₃ t₁ t₂ t₃, hw S hS h₁ h₂ h₃ t₁ t₂ t₃]
    abel
  apply sub_eq_zero.mp
  apply additive_vanish hT hd _ sub _ _ F hF
  · intro G hG ht hlow
    apply sub_eq_zero.mpr
    rw [hl G hG ht hlow]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hnx : x ∉ G.support := fun hh => hlow x hh ((hs x).mp hx).2
    rw [mult_zero G hnx,zero_smul]
  · intro y hy he
    apply sub_eq_zero.mpr
    unfold w
    rw [Finset.sum_eq_single_of_mem y ((hs y).mpr ⟨hy,he⟩)]
    · rw [mult,(pushforward_unit_pointClosure_stalk y).2,ENat.toNat_one,one_smul]
    · intro x hx hn
      have hnx : x ∉ (pointClosureUnitPushforward y).support := by
        rw [pointClosureUnitPushforward_support]
        exact fun e => hn (eq_of_mem_closure_of_dim_closure_eq he ((hs x).mp hx).2 e)
      rw [mult_zero _ hnx,zero_smul]

end
end RationalCurves.Positivity
