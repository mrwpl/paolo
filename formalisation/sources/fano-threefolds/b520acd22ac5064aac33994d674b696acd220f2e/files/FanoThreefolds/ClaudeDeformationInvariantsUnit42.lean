import FanoThreefolds.ClaudeDeformationInvariantsUnit08
import FanoThreefolds.ClaudeDeformationInvariantsUnit11
import FanoThreefolds.ClaudeDeformationInvariantsUnit34
import FanoThreefolds.ClaudeDeformationInvariantsUnit40

/-!
# Unit 42: assembly of the endpoint from the curve comparison

`CurveComparison₄₂ k` is the remaining *geometric* input (NOT assumed anywhere in the endpoint;
it must still be proved): for a Fano family over a quasi-compact base of finite type over `k`,
an irreducible closed curve `C` of the base and two rational points `x, y` of `C`,
`rank_ℤ Pic(Y_y) ≤ rank_ℤ Pic(Y_x)` and every divisibility of `-K_{Y_y}` holds for `-K_{Y_x}`.

This unit proves that it implies the full `DeformationInvariantsStatement`:
* the Picard number of a Fano member is the rank of its Picard group (Unit 34);
* curve propagation is local constancy (Unit 40), hence constancy on a connected base (Unit 11);
* the volume is handled by Unit 08, isomorphisms by Unit 04, chains by Unit 01.
-/

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

/-- The remaining geometric comparison along curves (a statement to be proved, not assumed). -/
def CurveComparison₄₂ (k : Type u) [Field k] : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b),
    LocallyOfFiniteType b → QuasiCompact b →
    ∀ C : TopologicalSpace.IrreducibleCloseds B, topologicalKrullDim (C : Set B) = 1 →
    ∀ x y : Spec (.of k) ⟶ B, x ≫ b = 𝟙 _ → y ≫ b = 𝟙 _ →
      x (IsLocalRing.closedPoint k) ∈ (C : Set B) →
      y (IsLocalRing.closedPoint k) ∈ (C : Set B) →
      (Module.rank ℤ (fiberObject D.f y).obj.picardGroup).toENat ≤
          (Module.rank ℤ (fiberObject D.f x).obj.picardGroup).toENat ∧
        ∀ n : ℤ, AnticanonicalDivisible (fiberObject D.f y) n →
          AnticanonicalDivisible (fiberObject D.f x) n

variable {k : Type u} [Field k]

/-- For a Fano member the Picard number is the integral rank of the Picard group. -/
theorem hasPicardNumber_iff_rank₄₂ [IsAlgClosed k] [CharZero k] {Y : SchemeOverField k}
    (hY : FanoMember Y) (ρ : ℕ∞) :
    HasPicardNumber Y ρ ↔ (Module.rank ℤ Y.obj.picardGroup).toENat = ρ := by
  obtain ⟨v, sm, dim, amp⟩ := hY
  letI := v
  letI := sm
  letI : Stacks.Ample.IsInvertibleModule Y.obj (sheafDual (canonicalBundle Y.map)) :=
    PanelG.threefoldAnticanonicalInvertible Y.map dim
  have h := picardNumber_eq_rank₃₄ Y.map dim amp
  constructor
  · rintro ⟨_, hv⟩
    exact h.symm.trans hv
  · intro hr
    exact ⟨v, h.trans hr⟩

/-- A property propagating along curves of Fano families agrees at both ends of a link. -/
theorem iff_of_familyLink_of_curves₄₂ [IsAlgClosed k] (Q : SchemeOverField k → Prop)
    (isoQ : ∀ X Z : SchemeOverField k, OverIso X Z → (Q X ↔ Q Z))
    (curve : ∀ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b),
      LocallyOfFiniteType b → QuasiCompact b →
      ∀ C : TopologicalSpace.IrreducibleCloseds B, topologicalKrullDim (C : Set B) = 1 →
      ∀ x y : Spec (.of k) ⟶ B, x ≫ b = 𝟙 _ → y ≫ b = 𝟙 _ →
        x (IsLocalRing.closedPoint k) ∈ (C : Set B) →
        y (IsLocalRing.closedPoint k) ∈ (C : Set B) →
        Q (fiberObject D.f x) → Q (fiberObject D.f y))
    {X Z : SchemeOverField k} (l : FamilyLink X Z) : Q X ↔ Q Z := by
  obtain ⟨B, b, D, p, q, hconn, hlft, hqc, _, hp, hq, iX, iZ⟩ := l
  haveI := hconn
  haveI := hlft
  haveI := hqc
  have h := rational_iff_of_locallyConstant b (fun r => Q (fiberObject D.f r))
    (fun r hr => exists_open_iff_of_curves₄₀ b _ (curve B b D hlft hqc) r hr) hp hq
  exact (isoQ _ _ iX).symm.trans (h.trans (isoQ _ _ iZ))

/-- **Assembly.** The curve comparison implies the complete target statement. -/
theorem deformationInvariants_of_curveComparison₄₂
    (H : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k], CurveComparison₄₂ k) :
    DeformationInvariantsStatement.{u} := by
  intro k _ _ _ X Z fX chain
  refine invariants_of_chain_steps (fun X Z fX e => primaryInvariantsAgree_of_overIso fX e)
    (fun X Z fX l => ?_) X Z fX chain
  have fZ := fanoMember_of_familyLink l
  refine ⟨fun ρ => ?_, fun n => ?_, hasAnticanonicalVolume_iff_of_familyLink l⟩
  · have key := iff_of_familyLink_of_curves₄₂ (fun Y => FanoMember Y ∧ HasPicardNumber Y ρ)
      (fun A C e => ⟨fun hA => ⟨(fano_iso_compatibility _ _ e).1 hA.1,
          (hasPicardNumber_iff_of_overIso e hA.1 ρ).1 hA.2⟩,
        fun hC => ⟨(fano_iso_compatibility _ _ e).2 hC.1,
          (hasPicardNumber_iff_of_overIso e ((fano_iso_compatibility _ _ e).2 hC.1) ρ).2 hC.2⟩⟩)
      (fun B b D hlft hqc C hC x y hx hy hxC hyC hQ => by
        have fy := D.fano y hy
        refine ⟨fy, ?_⟩
        have hρx := (hasPicardNumber_iff_rank₄₂ hQ.1 ρ).1 hQ.2
        rw [hasPicardNumber_iff_rank₄₂ fy]
        have h1 := (H k B b D hlft hqc C hC x y hx hy hxC hyC).1
        have h2 := (H k B b D hlft hqc C hC y x hy hx hyC hxC).1
        exact (le_antisymm h1 h2).trans hρx) l
    exact ⟨fun h => (key.1 ⟨fX, h⟩).2, fun h => (key.2 ⟨fZ, h⟩).2⟩
  · exact iff_of_familyLink_of_curves₄₂ (fun Y => AnticanonicalDivisible Y n)
      (fun A C e => anticanonicalDivisible_iff_of_overIso e n)
      (fun B b D hlft hqc C hC x y hx hy hxC hyC h =>
        (H k B b D hlft hqc C hC y x hy hx hyC hxC).2 n h) l

end FanoThreefolds.PanelF.Claude20261208
