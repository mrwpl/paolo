import FanoThreefolds.ClaudeDeformationInvariantsUnit44

/-!
# Unit 45: comparison of two Fano members from partial transport data

`antiClass₄₅ X hX` is the actual Picard class of the intrinsic anticanonical sheaf of a Fano
member. If for every finite set `s` of Picard classes of `X` there is a group `G` with maps
`α : G → Pic X`, `β : G → Pic Z` of equal kernels, `s ⊆ range α`, and an element sent to both
anticanonical classes, then `rank Pic X ≤ rank Pic Z` and every divisibility of `-K_X` holds
for `-K_Z`. (Only finitely many classes are ever needed at once.)
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

/-- The actual anticanonical Picard class of a Fano member. -/
noncomputable def antiClass₄₅ (X : SchemeOverField k) (hX : FanoMember X) :
    X.obj.picardGroup :=
  X.obj.picardClass (sheafDual (canonicalBundle X.map)) (by
    obtain ⟨v, sm, dim, _⟩ := hX
    let := v
    let := sm
    exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
      (PanelG.threefoldAnticanonicalInvertible X.map dim))

theorem anticanonicalDivisible_iff_antiClass₄₅ {X : SchemeOverField k} (hX : FanoMember X)
    (n : ℤ) : AnticanonicalDivisible X n ↔ ∃ L, antiClass₄₅ X hX = n • L := by
  obtain ⟨v, sm, dim, _⟩ := id hX
  constructor
  · rintro ⟨v', sm', dim', L, hL⟩
    exact ⟨L, hL⟩
  · rintro ⟨L, hL⟩
    exact ⟨v, sm, dim, L, hL⟩

/-- Partial transport: an injective map on the range of `α`. -/
theorem exists_injective_on_range₄₅ {G P Q : Type (u + 1)} [AddCommGroup G] [AddCommGroup P]
    [AddCommGroup Q] (α : G →+ P) (β : G →+ Q) (hker : ∀ g, α g = 0 ↔ β g = 0) :
    ∃ φ : α.range →+ Q, Function.Injective φ ∧ ∀ g, φ (α.rangeRestrict g) = β g :=
  exists_injective_of_ker_eq₄₄ α.rangeRestrict β α.rangeRestrict_surjective
    (fun g h => (hker g).1 (congrArg Subtype.val h))
    (fun g h => Subtype.ext ((hker g).2 h))

/-- **Comparison from partial transport data.** -/
theorem compare_of_core₄₅ {X Z : SchemeOverField k} (hX : FanoMember X) (hZ : FanoMember Z)
    (core : ∀ s : Finset X.obj.picardGroup, ∃ (G : Type (u + 1)) (_ : AddCommGroup G)
      (α : G →+ X.obj.picardGroup) (β : G →+ Z.obj.picardGroup),
      (∀ g, α g = 0 ↔ β g = 0) ∧ (∀ c ∈ s, ∃ g, α g = c) ∧
      ∃ κ, α κ = antiClass₄₅ X hX ∧ β κ = antiClass₄₅ Z hZ) :
    (Module.rank ℤ X.obj.picardGroup).toENat ≤ (Module.rank ℤ Z.obj.picardGroup).toENat ∧
      ∀ n : ℤ, AnticanonicalDivisible X n → AnticanonicalDivisible Z n := by
  constructor
  · refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
    rw [Cardinal.natCast_le_toENat] at hn ⊢
    obtain ⟨s, hs, hind⟩ := Module.le_rank_iff_exists_finset.1 hn
    obtain ⟨G, _, α, β, hker, hsurj, -⟩ := core s
    obtain ⟨φ, hφi, -⟩ := exists_injective_on_range₄₅ α β hker
    let v : ↥(s : Set X.obj.picardGroup) → α.range := fun c =>
      ⟨c.1, by obtain ⟨g, hg⟩ := hsurj c.1 c.2; exact ⟨g, hg⟩⟩
    have hv : LinearIndependent ℤ v := by
      apply LinearIndependent.of_comp (α.range.subtype.toIntLinearMap)
      exact hind
    have hw : LinearIndependent ℤ (φ.toIntLinearMap ∘ v) :=
      hv.map' φ.toIntLinearMap (LinearMap.ker_eq_bot.2 hφi)
    have hc := hw.cardinal_le_rank
    have e : Cardinal.mk ↥(s : Set X.obj.picardGroup) = n := by
      first
        | rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset, hs]
        | simp [hs]
    rw [e] at hc
    exact hc
  · intro n hn
    obtain ⟨L, hL⟩ := (anticanonicalDivisible_iff_antiClass₄₅ hX n).1 hn
    obtain ⟨G, _, α, β, hker, hsurj, κ, hκ, hκ'⟩ := core {L}
    obtain ⟨g₀, hg₀⟩ := hsurj L (Finset.mem_singleton_self L)
    obtain ⟨φ, -, hφ⟩ := exists_injective_on_range₄₅ α β hker
    refine (anticanonicalDivisible_iff_antiClass₄₅ hZ n).2 ⟨φ (α.rangeRestrict g₀), ?_⟩
    have h1 : α.rangeRestrict κ = n • α.rangeRestrict g₀ := by
      apply Subtype.ext
      change α κ = n • α g₀
      rw [hκ, hL, hg₀]
    rw [← hκ', ← hφ, h1, map_zsmul]

end FanoThreefolds.PanelF.Claude20261208
