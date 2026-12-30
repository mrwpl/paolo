import RationalCurves.LeadingCycles

/-! An additive invariant vanishing on lower supports is determined
by its values on the top-dimensional reduced components. -/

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

def Adds (T : Set X) (v : X.Modules → B) : Prop :=
  ∀ S : ShortComplex X.Modules, S.ShortExact →
    S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
    S.X₁.support ⊆ T → S.X₂.support ⊆ T → S.X₃.support ⊆ T →
    v S.X₂ = v S.X₁ + v S.X₃

def Below (d : ℕ) (F : X.Modules) : Prop :=
  ∀ x ∈ F.support, topologicalKrullDim (closure {x} : Set X) ≠ d

theorem below_inside (hT : IsClosed T) (hd : topologicalKrullDim T ≤ (d : WithBot ℕ∞))
    {y : X} (hy : y ∈ T) {F : X.Modules} (h : F.support ⊆ closure {y}) (hn : y ∉ F.support) :
    Below d F := by
  intro x hx he
  have hyx := specializes_iff_mem_closure.mpr (h hx)
  exact hn ((eq_of_specializes_of_dim_closure_eq hT hd he hy hyx).symm ▸ hx)

theorem additive_vanish (hT : IsClosed T) (hd : topologicalKrullDim T ≤ (d : WithBot ℕ∞))
    (v : X.Modules → B) (ha : Adds T v)
    (hl : ∀ F : X.Modules, F.IsCoherent → F.support ⊆ T → Below d F → v F = 0)
    (hg : ∀ y ∈ T, topologicalKrullDim (closure {y} : Set X) = d →
      v (pointClosureUnitPushforward y) = 0)
    (F : X.Modules) [F.IsCoherent] (hF : F.support ⊆ T) : v F = 0 := by
  apply devissage T (fun M => v M = 0) _ _ _ F hF
  · intro M hM hz
    have he := support_eq_empty_of_isZero hz
    exact hl M hM (he ▸ Set.empty_subset T) (by intro x hx; rw [he] at hx; contradiction)
  · intro S hS h₁ h₂ h₃ t₁ t₂ t₃
    have he := ha S hS h₁ h₂ h₃ t₁ t₂ t₃
    constructor
    · intro a b; rw [a,b,zero_add] at he; exact he.symm
    · intro a b; rw [he,a,b,add_zero]
  intro y hy G hG j hj
  let U := pointClosureUnitPushforward y
  have hu : U.IsCoherent := pointClosureUnitPushforward_isCoherent y
  have he : U.support = closure {y} := pointClosureUnitPushforward_support y
  have ht : U.support ⊆ T := he.symm ▸ hT.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
  have hjG := support_subset_of_mono j
  by_cases hyG : y ∈ G.support
  swap
  · exact hl G hG (hjG.trans ht) (below_inside hT hd hy (hjG.trans he.le) hyG)
  by_cases hdim : topologicalKrullDim (closure {y} : Set X) = d
  swap
  · apply hl G hG (hjG.trans ht)
    intro x hx hex
    have hyx := specializes_iff_mem_closure.mpr ((hjG.trans he.le) hx)
    exact hdim ((eq_of_specializes_of_dim_closure_eq hT hd hex hy hyx).symm ▸ hex)
  have hc := isCoherent_cokernel j
  have ht' := support_subset_of_epi (cokernel.π j)
  have hs := cokernelSequence_shortExact j
  have hlen := length_stalk_add_of_shortExact _ hs y
  have hone : Module.length (X.presheaf.stalk y) (G.stalk y) +
      Module.length (X.presheaf.stalk y) ((cokernel j).stalk y) = 1 :=
    hlen.symm.trans (pushforward_unit_pointClosure_stalk y).2
  have hz : Module.length (X.presheaf.stalk y) ((cokernel j).stalk y) = 0 := by
    have hn : Module.length (X.presheaf.stalk y) (G.stalk y) ≠ 0 :=
      fun e => (not_nontrivial_iff_subsingleton.mpr (Module.length_eq_zero_iff.mp e)) hyG
    by_contra hn'
    have hb := add_le_add (Order.one_le_iff_ne_zero.mpr hn) (Order.one_le_iff_ne_zero.mpr hn')
    rw [hone] at hb
    exact (by norm_num : ¬ (1:ℕ∞)+1 ≤ 1) hb
  have hlow := below_inside hT hd hy (ht'.trans he.le)
    (not_nontrivial_iff_subsingleton.mpr (Module.length_eq_zero_iff.mp hz))
  have eq : v U = v G + v (cokernel j) := ha _ hs hG hu hc (hjG.trans ht) ht (ht'.trans ht)
  rw [hl _ hc (ht'.trans ht) hlow,add_zero] at eq
  exact eq.symm.trans (hg y hy hdim)

end
end RationalCurves.Positivity
