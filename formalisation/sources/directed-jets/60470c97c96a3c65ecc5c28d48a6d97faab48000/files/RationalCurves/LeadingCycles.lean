import RationalCurves.LeadingPoints

/-! Stalk length on the largest components with integer multiplicity.
The additivity argument adapts SnapperLowDegreeInvariant.lean,
MiyaokaMori 19bb10861c147ef393d002cdb03489130b653880, frenzymath,
Apache-2.0. -/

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

variable {X : Scheme.{u}}

def mult (F : X.Modules) (ξ : X) : ℕ := (Module.length (X.presheaf.stalk ξ) (F.stalk ξ)).toNat

theorem mult_zero (F : X.Modules) {ξ : X} (h : ξ ∉ F.support) : mult F ξ = 0 := by
  have hs : Subsingleton (F.stalk ξ) := not_nontrivial_iff_subsingleton.mp h
  rw [mult,Module.length_eq_zero_iff.mpr hs]
  rfl

theorem mult_pos [IsLocallyNoetherian X] {F : X.Modules} [F.IsCoherent] {T : Set X}
    (hT : IsClosed T) {d : ℕ} (hTd : topologicalKrullDim T ≤ (d : WithBot ℕ∞))
    (hF : F.support ⊆ T) {ξ : X} (hξ : topologicalKrullDim (closure {ξ} : Set X) = d)
    (h : ξ ∈ F.support) : 0 < mult F ξ := by
  have hf := length_stalk_ne_top_of_forall_specializes F ξ fun η hηξ hη =>
    eq_of_specializes_of_dim_closure_eq hT hTd hξ (hF hη) hηξ
  have hne : Module.length (X.presheaf.stalk ξ) (F.stalk ξ) ≠ 0 :=
    fun e => (not_nontrivial_iff_subsingleton.mpr (Module.length_eq_zero_iff.mp e)) h
  exact ENat.toNat_pos hne hf

theorem mult_add_of_shortExact [AlgebraicGeometry.IsLocallyNoetherian X]
    (S : CategoryTheory.ShortComplex X.Modules) (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₃.IsCoherent] {T : Set X} (hT : IsClosed T) {d : ℕ}
    (hTd : topologicalKrullDim T ≤ (d : WithBot ℕ∞)) (h₁ : S.X₁.support ⊆ T) (h₃ : S.X₃.support ⊆ T)
    {ξ : X} (hξ : topologicalKrullDim (closure {ξ} : Set X) = (d : WithBot ℕ∞)) :
    mult S.X₂ ξ = mult S.X₁ ξ + mult S.X₃ ξ := by
  have hfin : ∀ (F : X.Modules) [F.IsCoherent], F.support ⊆ T →
      Module.length (X.presheaf.stalk ξ) (F.stalk ξ) ≠ ⊤ := fun F _ hF =>
    Scheme.Modules.length_stalk_ne_top_of_forall_specializes F ξ fun η hηξ hη =>
      eq_of_specializes_of_dim_closure_eq hT hTd hξ (hF hη) hηξ
  have h1 := hfin S.X₁ h₁
  have h3 := hfin S.X₃ h₃
  unfold mult
  rw [length_stalk_add_of_shortExact S hS ξ, ENat.toNat_add h1 h3]

end
end RationalCurves.Positivity
