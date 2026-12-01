import Negativity.PushforwardSemanticFiniteLocalIso

/-! Proper birational maps to normal schemes are isomorphisms over an
affine neighborhood of each codimension-one target point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem birationalMorphism_codimOne_exists_affineIsoNeighborhood
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (x : X) (hx : coheight x = 1) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ IsIso (f ∣_ W) := by
  obtain ⟨V, hxV, hfinite⟩ :=
    birationalMorphism_codimOne_exists_finiteNeighborhood hnormal f hf x hx
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  haveI : IsFinite (f ∣_ V) := hfinite
  haveI : IsFinite (f ∣_ W) :=
    isFinite_morphismRestrict_of_le f V W hWV
  haveI : Nonempty W := ⟨⟨x, hxW⟩⟩
  exact ⟨W, hW, hxW,
    finite_birational_normal_isIso_on_affine_of_finite_restrict hnormal f hf W hW⟩

end Negativity
