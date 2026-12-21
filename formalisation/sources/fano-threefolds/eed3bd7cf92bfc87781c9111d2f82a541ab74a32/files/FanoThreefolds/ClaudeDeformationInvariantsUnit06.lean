import FanoThreefolds.ClaudeDeformationInvariantsUnit05
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothFiberDimensionLocallyConstant
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension

/-!
# Unit 06: an actual Fano family is smooth of relative dimension three

The fibre dimension of the smooth morphism `D.f` is locally constant on the total space
(Stacks 02NM). Points lying over a rational point have fibre dimension three, since that
fibre is a smooth projective threefold. The locus where the fibre dimension differs from three
is open and closed, so its image in the connected base is open (flat, finite presentation) and
closed (proper); it misses the image of the given rational point, hence is empty.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

/-- Points of the total space lying over a rational point have fibre dimension three. -/
theorem fanoFamily_fiberDim_of_rational {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    (D : FanoFamily B b) (p : Spec (.of k) ⟶ B) (hp : p ≫ b = 𝟙 _)
    (x' : ↥(pullback D.f p)) :
    topologicalKrullDimAt (D.f.fiber (D.f (pullback.fst D.f p x')))
      (D.f.asFiber (pullback.fst D.f p x')) = ((3 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨v, sm, dim, _⟩ := D.fano p hp
  letI : IsProjectiveVariety k (pullback.snd D.f p) := v
  letI : Smooth (pullback.snd D.f p) := sm
  letI : MMP.Mori.IsVariety k (pullback.snd D.f p) := v.toIsVariety
  have : SmoothOfRelativeDimension 3 (pullback.snd D.f p) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety _ 3 dim
  have := D.smooth
  have h1 := topologicalKrullDimAt_fiber_eq_of_isPullback (IsPullback.of_hasPullback D.f p) x'
  have h2 := fiberDimensionAt_eq_of_smoothOfRelativeDimension (pullback.snd D.f p) 3 x'
  exact h1.symm.trans h2

/-- An actual Fano family over a connected base with a rational point is smooth of relative
dimension three. -/
theorem fanoFamily_smoothOfRelativeDimension_three {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    (D : FanoFamily B b) [ConnectedSpace B] (p : Spec (.of k) ⟶ B) (hp : p ≫ b = 𝟙 _) :
    SmoothOfRelativeDimension 3 D.f := by
  classical
  have := D.smooth
  have := D.proper
  let φ : D.total → WithBot ℕ∞ := fun y => topologicalKrullDimAt (D.f.fiber (D.f y))
    (D.f.asFiber y)
  let T : Set D.total := {y | φ y = ((3 : ℕ) : WithBot ℕ∞)}
  have hloc : ∀ y, ∃ V : D.total.Opens, y ∈ V ∧ ∀ z ∈ V, φ z = φ y := by
    intro y
    obtain ⟨V, hyV, n, hn⟩ := exists_isOpen_fiberDimensionAt_eq_of_smooth D.f y
    exact ⟨V, hyV, fun z hz => (hn z hz).trans (hn y hyV).symm⟩
  have hTopen : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hyV, hV⟩ := hloc y
    exact ⟨V, fun z hz => (hV z hz).trans hy, V.2, hyV⟩
  have hTcopen : IsOpen Tᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hyV, hV⟩ := hloc y
    exact ⟨V, fun z hz h => hy ((hV z hz).symm.trans h), V.2, hyV⟩
  have : UniversallyOpen D.f := universallyOpen_of_flat_of_locallyOfFinitePresentation D.f
  have himOpen : IsOpen (D.f.base '' Tᶜ) := D.f.isOpenMap _ hTcopen
  have himClosed : IsClosed (D.f.base '' Tᶜ) := D.f.isClosedMap _ hTopen.isClosed_compl
  rcases isClopen_iff.1 ⟨himClosed, himOpen⟩ with h | h
  · have hT : ∀ y, φ y = ((3 : ℕ) : WithBot ℕ∞) := by
      intro y
      by_contra hy
      have hmem : D.f.base y ∈ D.f.base '' Tᶜ := ⟨y, hy, rfl⟩
      rw [h] at hmem
      exact hmem
    exact Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq D.f 3 hT
  · exfalso
    let pt : Spec (.of k) := IsLocalRing.closedPoint k
    have hmem : p.base pt ∈ D.f.base '' Tᶜ := h ▸ Set.mem_univ _
    obtain ⟨y, hy, hfy⟩ := hmem
    obtain ⟨x', hx1, _⟩ := Scheme.Pullback.exists_preimage_pullback y pt hfy
    apply hy
    have key := fanoFamily_fiberDim_of_rational D p hp x'
    rw [hx1] at key
    exact key

end FanoThreefolds.PanelF.Claude20261208
