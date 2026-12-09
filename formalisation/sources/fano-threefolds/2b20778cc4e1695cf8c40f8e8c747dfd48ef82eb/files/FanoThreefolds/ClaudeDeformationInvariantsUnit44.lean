import FanoThreefolds.ClaudeDeformationInvariantsUnit37
import FanoThreefolds.ClaudeDeformationInvariantsUnit07

/-!
# Unit 44: bridges between rational fibres

Pure group theory: if `α : G → P` is surjective and `α, β : G → Q` have the same kernel, then
`β ∘ α⁻¹` is a well defined injective homomorphism `P → Q`; so `rank P ≤ rank Q` and divisibility
of `α κ` gives divisibility of `β κ`.

Geometric form: for an actual Fano family over a connected base of finite type over `k`, the
anticanonical class of a rational fibre is the fibre restriction of the actual relative
anticanonical class (Unit 07), and the kernel of the fibre restriction does not depend on the
rational point (Unit 37). Hence a surjective fibre restriction at `s` yields the comparison of
Picard ranks and anticanonical divisibility from `s` to any other rational point `s'`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v w
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

/-- Transport along a surjection with the same kernel. -/
theorem exists_injective_of_ker_eq₄₄ {G : Type w} {P Q : Type v} [AddCommGroup G]
    [AddCommGroup P] [AddCommGroup Q] (α : G →+ P) (β : G →+ Q) (hα : Function.Surjective α)
    (h1 : ∀ g, α g = 0 → β g = 0) (h2 : ∀ g, β g = 0 → α g = 0) :
    ∃ φ : P →+ Q, Function.Injective φ ∧ ∀ g, φ (α g) = β g := by
  have key : ∀ g g', α g = α g' → β g = β g' := by
    intro g g' h
    have := h1 (g - g') (by rw [map_sub, h, sub_self])
    rw [map_sub, sub_eq_zero] at this
    exact this
  let φf : P → Q := fun p => β (Classical.choose (hα p))
  have hφ : ∀ g, φf (α g) = β g := fun g => key _ _ (Classical.choose_spec (hα (α g)))
  refine ⟨AddMonoidHom.mk' φf ?_, ?_, hφ⟩
  · intro p q
    obtain ⟨g, rfl⟩ := hα p
    obtain ⟨h, rfl⟩ := hα q
    rw [← map_add, hφ, hφ, hφ, map_add]
  · intro p q hpq
    obtain ⟨g, rfl⟩ := hα p
    obtain ⟨h, rfl⟩ := hα q
    change φf (α g) = φf (α h) at hpq
    rw [hφ, hφ] at hpq
    have := h2 (g - h) (by rw [map_sub, hpq, sub_self])
    rw [map_sub, sub_eq_zero] at this
    exact this

theorem rank_toENat_le_of_injective₄₄ {P Q : Type v} [AddCommGroup P] [AddCommGroup Q]
    (φ : P →+ Q) (hφ : Function.Injective φ) :
    (Module.rank ℤ P).toENat ≤ (Module.rank ℤ Q).toENat :=
  Cardinal.toENat.monotone' (LinearMap.rank_le_of_injective φ.toIntLinearMap hφ)

variable {k : Type u} [Field k]

/-- The actual relative anticanonical Picard class of a Fano family over a connected base. -/
noncomputable def relAnticanonicalClass₄₄ {S : Scheme.{u}} {σ : S ⟶ Spec (.of k)}
    (F : FanoFamily S σ) [ConnectedSpace S] (s : Spec (.of k) ⟶ S) (hs : s ≫ σ = 𝟙 _) :
    F.total.picardGroup :=
  F.total.picardClass (sheafDual (relCanonical F)) (relAnticanonical_invertible F s hs)

/-- Divisibility of `-K` of a rational fibre is divisibility of the fibre restriction of the
relative anticanonical class. -/
theorem anticanonicalDivisible_iff_restrict₄₄ {S : Scheme.{u}} {σ : S ⟶ Spec (.of k)}
    (F : FanoFamily S σ) [ConnectedSpace S] (s₀ : Spec (.of k) ⟶ S) (hs₀ : s₀ ≫ σ = 𝟙 _)
    (s : Spec (.of k) ⟶ S) (hs : s ≫ σ = 𝟙 _) (n : ℤ) :
    AnticanonicalDivisible (fiberObject F.f s) n ↔
      ∃ L, fibreRestrict₃₇ F s (relAnticanonicalClass₄₄ F s₀ hs₀) = n • L := by
  obtain ⟨v, sm, dim, _⟩ := F.fano s hs
  have hinv := isInvertible_fibre₃₇ F _ (relAnticanonical_invertible F s₀ hs₀) s
  have e1 : fibreRestrict₃₇ F s (relAnticanonicalClass₄₄ F s₀ hs₀) =
      (fiberObject F.f s).obj.picardClass _ hinv :=
    Stacks.SheafOfModules.pullbackPicardHom_picardClass _ _ _
  let := v
  let := sm
  have hA : Stacks.SheafOfModules.IsInvertible (fiberObject F.f s).obj.presheaf
      (fiberObject F.f s).obj.ringCatIsSheaf (sheafDual (canonicalBundle (fiberObject F.f s).map)) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
      (PanelG.threefoldAnticanonicalInvertible (fiberObject F.f s).map dim)
  have e2 : (fiberObject F.f s).obj.picardClass _ hinv =
      (fiberObject F.f s).obj.picardClass _ hA :=
    ((fiberObject F.f s).obj.picardClass_eq_iff _ _ _ _).2
      ⟨fibreAnticanonicalIso F s₀ hs₀ s⟩
  constructor
  · rintro ⟨v', sm', dim', L, hL⟩
    exact ⟨L, e1.trans (e2.trans hL)⟩
  · rintro ⟨L, hL⟩
    exact ⟨v, sm, dim, L, (e2.symm.trans e1.symm).trans hL⟩

/-- **General bridge.** A group `G` mapping onto `Pic(Y_s)` and to `Pic(Y_{s'})` with the same
kernel and compatible anticanonical classes transports rank and divisibility. -/
theorem bridge_of_maps₄₄ {S S' : Scheme.{u}} {σ : S ⟶ Spec (.of k)} {σ' : S' ⟶ Spec (.of k)}
    (F : FanoFamily S σ) (F' : FanoFamily S' σ') [ConnectedSpace S] [ConnectedSpace S']
    {s : Spec (.of k) ⟶ S} {s' : Spec (.of k) ⟶ S'} (hs : s ≫ σ = 𝟙 _) (hs' : s' ≫ σ' = 𝟙 _)
    {G : Type w} [AddCommGroup G] (α : G →+ (fiberObject F.f s).obj.picardGroup)
    (β : G →+ (fiberObject F'.f s').obj.picardGroup) (hα : Function.Surjective α)
    (h1 : ∀ g, α g = 0 → β g = 0) (h2 : ∀ g, β g = 0 → α g = 0) (κ : G)
    (hκ : α κ = fibreRestrict₃₇ F s (relAnticanonicalClass₄₄ F s hs))
    (hκ' : β κ = fibreRestrict₃₇ F' s' (relAnticanonicalClass₄₄ F' s' hs')) :
    (Module.rank ℤ (fiberObject F.f s).obj.picardGroup).toENat ≤
        (Module.rank ℤ (fiberObject F'.f s').obj.picardGroup).toENat ∧
      ∀ n : ℤ, AnticanonicalDivisible (fiberObject F.f s) n →
        AnticanonicalDivisible (fiberObject F'.f s') n := by
  obtain ⟨φ, hinj, hφ⟩ := exists_injective_of_ker_eq₄₄ α β hα h1 h2
  refine ⟨rank_toENat_le_of_injective₄₄ φ hinj, fun n hn => ?_⟩
  obtain ⟨L, hL⟩ := (anticanonicalDivisible_iff_restrict₄₄ F s hs s hs n).1 hn
  refine (anticanonicalDivisible_iff_restrict₄₄ F' s' hs' s' hs' n).2 ⟨φ L, ?_⟩
  rw [← hκ', ← hφ, hκ, hL, map_zsmul]

/-- **Bridge along one connected base.** -/
theorem bridge₄₄ [IsAlgClosed k] [CharZero k] {S : Scheme.{u}} {σ : S ⟶ Spec (.of k)}
    (F : FanoFamily S σ) [LocallyOfFiniteType σ] [ConnectedSpace S]
    {s s' : Spec (.of k) ⟶ S} (hs : s ≫ σ = 𝟙 _) (hs' : s' ≫ σ = 𝟙 _)
    (hsurj : Function.Surjective (fibreRestrict₃₇ F s)) :
    (Module.rank ℤ (fiberObject F.f s).obj.picardGroup).toENat ≤
        (Module.rank ℤ (fiberObject F.f s').obj.picardGroup).toENat ∧
      ∀ n : ℤ, AnticanonicalDivisible (fiberObject F.f s) n →
        AnticanonicalDivisible (fiberObject F.f s') n :=
  bridge_of_maps₄₄ F F hs hs' (fibreRestrict₃₇ F s) (fibreRestrict₃₇ F s') hsurj
    (fun g h => (fibreRestrict_eq_zero_iff₃₇ F g hs hs').1 h)
    (fun g h => (fibreRestrict_eq_zero_iff₃₇ F g hs hs').2 h)
    (relAnticanonicalClass₄₄ F s hs) rfl rfl

end FanoThreefolds.PanelF.Claude20261208
