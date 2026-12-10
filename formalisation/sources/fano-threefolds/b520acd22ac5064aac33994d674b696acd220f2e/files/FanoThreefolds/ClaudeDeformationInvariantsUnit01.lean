import FanoThreefolds.ClaudeDeformationInvariantsTarget
import FanoThreefolds.APIDeformationRelationUnit02

/-!
# Unit 01: chain bookkeeping for deformation invariants

This unit contains only the formal part of the argument:

* the Fano condition propagates along a finite chain (each `FamilyLink` lands on an actual
  rational fibre of a `FanoFamily`, and the Fano condition is invariant under over-field
  isomorphism by the accepted `fano_iso_compatibility`);
* the exact index and the numerical label are determined by the three primary invariants
  (Picard number, divisibility of the anticanonical class, anticanonical volume);
* a chain-lifting principle: agreement of primary invariants along single steps gives
  agreement along chains.

No constancy of any invariant is assumed here; the step hypotheses of
`invariants_of_chain_steps` are explicit arguments which still have to be discharged by
actual geometry (see `HANDOFF.md`).
-/

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

/-- The target fibre of a family link is an actual Fano threefold. -/
theorem fanoMember_of_familyLink {X Z : SchemeOverField k} (h : FamilyLink X Z) :
    FanoMember Z := by
  obtain ⟨B, b, D, p, q, _, _, _, _, _, hq, _, iZ⟩ := h
  exact (fano_iso_compatibility _ _ iZ).1 (D.fano q hq)

/-- The three primary invariants agree. -/
def PrimaryInvariantsAgree (X Z : SchemeOverField k) : Prop :=
  (∀ rho : ℕ∞, HasPicardNumber X rho ↔ HasPicardNumber Z rho) ∧
  (∀ n : ℤ, AnticanonicalDivisible X n ↔ AnticanonicalDivisible Z n) ∧
  (∀ vol : ℤ, HasAnticanonicalVolume X vol ↔ HasAnticanonicalVolume Z vol)

theorem primaryInvariantsAgree_refl (X : SchemeOverField k) : PrimaryInvariantsAgree X X :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem primaryInvariantsAgree_symm {X Z : SchemeOverField k}
    (h : PrimaryInvariantsAgree X Z) : PrimaryInvariantsAgree Z X :=
  ⟨fun r => (h.1 r).symm, fun n => (h.2.1 n).symm, fun v => (h.2.2 v).symm⟩

theorem primaryInvariantsAgree_trans {X Y Z : SchemeOverField k}
    (h₁ : PrimaryInvariantsAgree X Y) (h₂ : PrimaryInvariantsAgree Y Z) :
    PrimaryInvariantsAgree X Z :=
  ⟨fun r => (h₁.1 r).trans (h₂.1 r), fun n => (h₁.2.1 n).trans (h₂.2.1 n),
    fun v => (h₁.2.2 v).trans (h₂.2.2 v)⟩

/-- The exact index is determined by the divisibility predicate. -/
theorem hasExactIndex_iff_of_divisible {X Z : SchemeOverField k}
    (h : ∀ n : ℤ, AnticanonicalDivisible X n ↔ AnticanonicalDivisible Z n) (r : ℤ) :
    HasExactIndex X r ↔ HasExactIndex Z r := by
  have hs : {n : ℤ | 0 < n ∧ AnticanonicalDivisible X n} =
      {n : ℤ | 0 < n ∧ AnticanonicalDivisible Z n} := by
    ext n
    simp only [Set.mem_setOf_eq, h n]
  unfold HasExactIndex
  rw [hs]

/-- The full list of invariants in the target follows from the primary ones. -/
theorem allInvariants_of_primary {X Z : SchemeOverField k} (h : PrimaryInvariantsAgree X Z) :
    (∀ rho : ℕ∞, HasPicardNumber X rho ↔ HasPicardNumber Z rho) ∧
    (∀ n : ℤ, AnticanonicalDivisible X n ↔ AnticanonicalDivisible Z n) ∧
    (∀ r : ℤ, HasExactIndex X r ↔ HasExactIndex Z r) ∧
    (∀ vol : ℤ, HasAnticanonicalVolume X vol ↔ HasAnticanonicalVolume Z vol) ∧
    (∀ (rho : ℕ∞) (r d : ℤ), HasNumericalLabel X rho r d ↔ HasNumericalLabel Z rho r d) := by
  obtain ⟨hp, hd, hv⟩ := h
  have hi := hasExactIndex_iff_of_divisible hd
  refine ⟨hp, hd, hi, hv, fun rho r d => ?_⟩
  unfold HasNumericalLabel
  exact and_congr (hp rho) (and_congr (hi r) (hv _))

/-- Chain lifting: single-step agreement (from a Fano source) gives agreement along every
finite chain, and the Fano condition propagates. -/
theorem fano_and_primary_of_chain
    (iso : ∀ X Z : SchemeOverField k, FanoMember X → OverIso X Z → PrimaryInvariantsAgree X Z)
    (link : ∀ X Z : SchemeOverField k, FanoMember X → FamilyLink X Z →
      PrimaryInvariantsAgree X Z)
    (X Z : SchemeOverField k) (fano : FanoMember X) (chain : DeformationEquivalent X Z) :
    FanoMember Z ∧ PrimaryInvariantsAgree X Z := by
  induction chain with
  | refl => exact ⟨fano, primaryInvariantsAgree_refl X⟩
  | tail _ step ih =>
    obtain ⟨fY, rXY⟩ := ih
    rcases step with e | l
    · exact ⟨(fano_iso_compatibility _ _ e).1 fY,
        primaryInvariantsAgree_trans rXY (iso _ _ fY e)⟩
    · exact ⟨fanoMember_of_familyLink l, primaryInvariantsAgree_trans rXY (link _ _ fY l)⟩

/-- The Fano condition alone propagates along chains (no invariants needed). -/
theorem fanoMember_of_chain (X Z : SchemeOverField k) (fano : FanoMember X)
    (chain : DeformationEquivalent X Z) : FanoMember Z := by
  induction chain with
  | refl => exact fano
  | tail _ step ih =>
    rcases step with e | l
    · exact (fano_iso_compatibility _ _ e).1 ih
    · exact fanoMember_of_familyLink l

/-- Reduction of the target conclusion to the two kinds of single steps. -/
theorem invariants_of_chain_steps
    (iso : ∀ X Z : SchemeOverField k, FanoMember X → OverIso X Z → PrimaryInvariantsAgree X Z)
    (link : ∀ X Z : SchemeOverField k, FanoMember X → FamilyLink X Z →
      PrimaryInvariantsAgree X Z)
    (X Z : SchemeOverField k) (fano : FanoMember X) (chain : DeformationEquivalent X Z) :
    FanoMember Z ∧
    (∀ rho : ℕ∞, HasPicardNumber X rho ↔ HasPicardNumber Z rho) ∧
    (∀ n : ℤ, AnticanonicalDivisible X n ↔ AnticanonicalDivisible Z n) ∧
    (∀ r : ℤ, HasExactIndex X r ↔ HasExactIndex Z r) ∧
    (∀ vol : ℤ, HasAnticanonicalVolume X vol ↔ HasAnticanonicalVolume Z vol) ∧
    (∀ (rho : ℕ∞) (r d : ℤ), HasNumericalLabel X rho r d ↔ HasNumericalLabel Z rho r d) := by
  obtain ⟨fZ, h⟩ := fano_and_primary_of_chain iso link X Z fano chain
  exact ⟨fZ, allInvariants_of_primary h⟩

end FanoThreefolds.PanelF.Claude20261208
