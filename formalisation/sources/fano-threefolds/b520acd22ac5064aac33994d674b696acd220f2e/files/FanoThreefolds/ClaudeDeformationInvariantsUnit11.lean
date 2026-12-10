import FanoThreefolds.ClaudeDeformationInvariantsUnit01
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Unit 11: from local constancy at rational points to constancy on a connected base

Let `B` be a connected scheme, locally of finite type over an algebraically closed field `k`.
If a property of rational points is locally constant (every rational point has an open
neighbourhood on whose rational points the property agrees with its value at the point), then it
is constant on all rational points.  The proof uses that `B` is a Jacobson space and that closed
points of `B` are exactly the images of rational points (`pointOfClosedPoint`).

This is the "connectedness transfer" step of the deformation-invariance argument.  The
remaining (deep) inputs are the local constancy statements themselves; see `HANDOFF.md`.
-/

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A locally constant property of rational points of a connected scheme locally of finite type
over an algebraically closed field is constant. -/
theorem rational_iff_of_locallyConstant {B : Scheme.{u}} (b : B ⟶ Spec (.of k))
    [LocallyOfFiniteType b] [ConnectedSpace B]
    (P : (Spec (.of k) ⟶ B) → Prop)
    (loc : ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ → ∃ W : Set B, IsOpen W ∧
      p (IsLocalRing.closedPoint k) ∈ W ∧
      ∀ q : Spec (.of k) ⟶ B, q ≫ b = 𝟙 _ → q (IsLocalRing.closedPoint k) ∈ W →
        (P q ↔ P p))
    {p q : Spec (.of k) ⟶ B} (hp : p ≫ b = 𝟙 _) (hq : q ≫ b = 𝟙 _) : P p ↔ P q := by
  classical
  haveI : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace b
  choose W hWo hWm hW using loc
  have hrat : ∀ x : B, IsClosed ({x} : Set B) →
      ∃ r : Spec (.of k) ⟶ B, r ≫ b = 𝟙 _ ∧ r (IsLocalRing.closedPoint k) = x :=
    fun x hx => ⟨pointOfClosedPoint b x hx, pointOfClosedPoint_comp b x hx,
      pointOfClosedPoint_apply b x hx _⟩
  let U : Set B := ⋃ (r : Spec (.of k) ⟶ B) (hr : r ≫ b = 𝟙 _) (_ : P r), W r hr
  let V : Set B := ⋃ (r : Spec (.of k) ⟶ B) (hr : r ≫ b = 𝟙 _) (_ : ¬ P r), W r hr
  have hUo : IsOpen U :=
    isOpen_iUnion fun r => isOpen_iUnion fun hr => isOpen_iUnion fun _ => hWo r hr
  have hVo : IsOpen V :=
    isOpen_iUnion fun r => isOpen_iUnion fun hr => isOpen_iUnion fun _ => hWo r hr
  have hdisj : U ∩ V = ∅ := by
    by_contra hne
    obtain ⟨x, ⟨hxU, hxV⟩, hxc⟩ := nonempty_inter_closedPoints
      (Set.nonempty_iff_ne_empty.2 hne) (hUo.inter hVo).isLocallyClosed
    obtain ⟨s, hs, rfl⟩ := hrat x hxc
    simp only [U, V, Set.mem_iUnion] at hxU hxV
    obtain ⟨r1, hr1, h1, m1⟩ := hxU
    obtain ⟨r2, hr2, h2, m2⟩ := hxV
    exact h2 ((hW r2 hr2 s hs m2).1 ((hW r1 hr1 s hs m1).2 h1))
  have hcov : U ∪ V = Set.univ := by
    by_contra hne
    have hne' : (U ∪ V)ᶜ.Nonempty := Set.nonempty_compl.2 hne
    obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne'
      (hUo.union hVo).isClosed_compl.isLocallyClosed
    obtain ⟨s, hs, rfl⟩ := hrat x hxc
    apply hx
    by_cases h : P s
    · exact Or.inl (Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, Set.mem_iUnion.2 ⟨h, hWm s hs⟩⟩⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, Set.mem_iUnion.2 ⟨h, hWm s hs⟩⟩⟩)
  have hUV : U = Vᶜ := by
    ext x
    constructor
    · intro hxU hxV
      have hx : x ∈ U ∩ V := ⟨hxU, hxV⟩
      rw [hdisj] at hx
      exact hx
    · intro hxV
      have hx : x ∈ U ∪ V := by rw [hcov]; trivial
      rcases hx with h | h
      · exact h
      · exact absurd h hxV
  have hclopen : IsClopen U := ⟨by rw [hUV]; exact hVo.isClosed_compl, hUo⟩
  have hmem : ∀ s : Spec (.of k) ⟶ B, s ≫ b = 𝟙 _ →
      (P s ↔ s (IsLocalRing.closedPoint k) ∈ U) := by
    intro s hs
    constructor
    · intro h
      exact Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, Set.mem_iUnion.2 ⟨h, hWm s hs⟩⟩⟩
    · intro h
      by_contra hn
      have hV : s (IsLocalRing.closedPoint k) ∈ V :=
        Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, Set.mem_iUnion.2 ⟨hn, hWm s hs⟩⟩⟩
      have hx : s (IsLocalRing.closedPoint k) ∈ U ∩ V := ⟨h, hV⟩
      rw [hdisj] at hx
      exact hx
  rw [hmem p hp, hmem q hq]
  rcases isClopen_iff.1 hclopen with h | h
  · rw [h]; simp
  · rw [h]; simp

/-- Reduction of constancy along a `FamilyLink` to local constancy in families: a predicate on
`k`-schemes that is invariant under over-field isomorphism and is locally constant on the
rational fibres of every `FanoFamily` over a connected finite-type base takes the same value at
both ends of a family link. -/
theorem iff_of_familyLink_of_locallyConstant
    (Q : SchemeOverField k → Prop)
    (isoQ : ∀ X Z : SchemeOverField k, OverIso X Z → (Q X ↔ Q Z))
    (loc : ∀ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b),
      LocallyOfFiniteType b →
      ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ → ∃ W : Set B, IsOpen W ∧
        p (IsLocalRing.closedPoint k) ∈ W ∧
        ∀ q : Spec (.of k) ⟶ B, q ≫ b = 𝟙 _ → q (IsLocalRing.closedPoint k) ∈ W →
          (Q (fiberObject D.f q) ↔ Q (fiberObject D.f p)))
    {X Z : SchemeOverField k} (l : FamilyLink X Z) : Q X ↔ Q Z := by
  obtain ⟨B, b, D, p, q, hconn, hlft, _, _, hp, hq, iX, iZ⟩ := l
  haveI := hconn
  haveI := hlft
  have h := rational_iff_of_locallyConstant b (fun r => Q (fiberObject D.f r))
    (loc B b D hlft) hp hq
  exact (isoQ _ _ iX).symm.trans (h.trans (isoQ _ _ iZ))

end FanoThreefolds.PanelF.Claude20261208
