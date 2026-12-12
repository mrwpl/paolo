import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Generic proper-image open: points of the base none of whose preimages leave a given
open `D` of the source. Over such a point, a cartesian fibre inherits the relative
dimension of `D.ι ≫ f`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus

/-- The complement of the image of the complement of `D`; open because `f` is proper. -/
noncomputable def avoidOpen {X B : Scheme.{u}} (f : X ⟶ B) [IsProper f] (D : X.Opens) :
    B.Opens :=
  ⟨(f '' ((D : Set X)ᶜ))ᶜ, (f.isClosedMap _ D.isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_avoidOpen_iff {X B : Scheme.{u}} (f : X ⟶ B) [IsProper f] (D : X.Opens) (b : B) :
    b ∈ avoidOpen f D ↔ ∀ x : X, f x = b → x ∈ D := by
  change b ∉ f '' ((D : Set X)ᶜ) ↔ _
  constructor
  · intro h x hx
    by_contra hn
    exact h ⟨x, hn, hx⟩
  · rintro h ⟨x, hn, hx⟩
    exact hn (h x hx)

/-- A cartesian square over a morphism landing in `avoidOpen f D` has its left side smooth
of the relative dimension of `D.ι ≫ f`. -/
theorem smoothOfRelativeDimension_of_isPullback_avoid {X B T F : Scheme.{u}} (f : X ⟶ B)
    [IsProper f] (D : X.Opens) (n : ℕ) [SmoothOfRelativeDimension n (D.ι ≫ f)]
    (t : T ⟶ B) (ht : ∀ p : T, t p ∈ avoidOpen f D) (c : F ⟶ X) (h : F ⟶ T)
    (sq : IsPullback c h f t) : SmoothOfRelativeDimension n h := by
  have hrange : Set.range c ⊆ Set.range D.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    refine (mem_avoidOpen_iff f D _).mp (ht (h z)) (c z) ?_
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
  have hbig := (IsOpenImmersion.isPullback_lift_id c D.ι hrange).paste_vert sq
  rw [Category.id_comp] at hbig
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (self := smoothOfRelativeDimension_isStableUnderBaseChange n) hbig inferInstance

/-- If the base point is hit by `D`, the cartesian fibre over a field is nonempty. -/
theorem nonempty_of_isPullback_image {X B F : Scheme.{u}} (f : X ⟶ B) (D : X.Opens)
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ B) (c : F ⟶ X) (h : F ⟶ Spec (.of K))
    (sq : IsPullback c h f t) (hit : t (IsLocalRing.closedPoint K) ∈ f '' (D : Set X)) :
    Nonempty F := by
  obtain ⟨x, -, hx⟩ := hit
  obtain ⟨z, -, -⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint K) hx
  exact ⟨z⟩

end FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus
