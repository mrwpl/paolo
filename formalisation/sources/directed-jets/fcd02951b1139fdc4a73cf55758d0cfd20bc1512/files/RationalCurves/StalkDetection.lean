import RationalCurves.FiniteKernelTests
import RationalCurves.FreePoleSystems

/-! A coherent sheaf on a projective scheme has a finite set of points
at which simultaneous vanishing of germs detects the zero section.
Allow general submodules of stalks so the same construction detects
nonvanishing in the residue fibre. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable (K : Type u) [Field K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable (F : X.Modules)

def localCondition (x : X) (M : Submodule (X.presheaf.stalk x) (F.stalk x)) :
    Submodule K (sheafCohomology X F 0) where
  carrier := {v | F.presheaf.germ ⊤ x trivial (sheafCohomologyZeroEquiv F v) ∈ M}
  add_mem' := by
    intro a b ha hb
    change F.presheaf.germ ⊤ x trivial (sheafCohomologyZeroEquiv F (a+b)) ∈ M
    rw [map_add,map_add]
    exact M.add_mem ha hb
  zero_mem' := by
    change F.presheaf.germ ⊤ x trivial (sheafCohomologyZeroEquiv F 0) ∈ M
    rw [map_zero,map_zero]
    exact M.zero_mem
  smul_mem' := by
    intro a v hv
    change F.presheaf.germ ⊤ x trivial (sheafCohomologyZeroEquiv F (a • v)) ∈ M
    rw [sheafCohomologyZeroEquiv_smulOver]
    let r : Γ(X,⊤) := scalarMap K (X := X) a
    let t : Γ(F,⊤) := sheafCohomologyZeroEquiv F v
    have h : F.presheaf.germ ⊤ x trivial (r • t) =
        X.presheaf.germ ⊤ x trivial r • F.presheaf.germ ⊤ x trivial t :=
      PresheafOfModules.germ_smul (R := X.presheaf) F.val x ⊤ trivial r t
    change F.presheaf.germ ⊤ x trivial (r • t) ∈ M
    rw [h]
    exact M.smul_mem _ hv

theorem detect (hp : IsProjectiveOver K X) [F.IsCoherent] :
    ∃ s : Finset X, ∀ v : sheafCohomology X F 0, (∀ x ∈ s,
        F.presheaf.germ ⊤ x trivial (sheafCohomologyZeroEquiv F v) = 0) → v = 0 := by
  have := finite K hp F
  let p := fun x : X => localCondition K F x ⊥
  have ext : ∀ v, (∀ x, v ∈ p x) → v = 0 := by
    intro v hv
    apply (sheafCohomologyZeroEquiv F).injective
    rw [map_zero]
    apply TopCat.Presheaf.section_ext (⟨F.presheaf,F.isSheaf⟩ : TopCat.Sheaf Ab X) ⊤
    intro x hx
    change F.presheaf.germ ⊤ x hx (sheafCohomologyZeroEquiv F v) =
      F.presheaf.germ ⊤ x hx 0
    rw [map_zero]
    exact hv x
  exact finitely_detect p ext

theorem avoid [Infinite K] [F.IsLineBundle] (hf : Free F) (s : Finset X) :
    ∃ t : Γ(F,⊤), ∀ x ∈ s, x ∈ F.nonvanishingLocus t := by
  let p := fun x : X => localCondition K F x
    ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)) • ⊤)
  have hp : ∀ x : X, p x ≠ ⊤ := by
    intro x he
    obtain ⟨t,ht⟩ := hf x
    have hm : (sheafCohomologyZeroEquiv F).symm t ∈ p x := he.symm ▸ Submodule.mem_top
    apply ht
    change F.presheaf.germ ⊤ x trivial
      ((sheafCohomologyZeroEquiv F) ((sheafCohomologyZeroEquiv F).symm t)) ∈
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) •
        (⊤ : Submodule (X.presheaf.stalk x) (F.stalk x)) at hm
    rwa [LinearEquiv.apply_symm_apply] at hm
  obtain ⟨v,hv⟩ := avoid_proper p hp s
  exact ⟨sheafCohomologyZeroEquiv F v,hv⟩

end
end RationalCurves.Positivity
