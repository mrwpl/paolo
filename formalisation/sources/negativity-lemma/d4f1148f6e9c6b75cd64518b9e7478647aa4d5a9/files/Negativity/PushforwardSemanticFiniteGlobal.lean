import Negativity.PushforwardSemanticFiniteIso

/-! Global finite birational normal-target isomorphism, obtained by
checking the compiled affine theorem on the target's canonical affine
cover and using Mathlib's Zariski-local isomorphism property. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MorphismProperty

namespace Negativity

universe u

theorem finite_birational_normal_isIso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) [IsFinite f] :
    IsIso f := by
  let U : X → X.Opens := fun x => by
    letI : IsOpenImmersion (X.affineCover.f (X.affineCover.idx x)) :=
      X.affineCover.map_prop (X.affineCover.idx x)
    exact (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hcover : ⨆ x, U x = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hx : x ∈ U x := by
      exact X.affineCover.covers x
    exact (le_iSup U x) hx
  have hlocal (x : X) : IsIso (f ∣_ U x) := by
    letI : IsOpenImmersion (X.affineCover.f (X.affineCover.idx x)) :=
      X.affineCover.map_prop (X.affineCover.idx x)
    have hV : IsAffineOpen (U x) :=
      isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x))
    haveI : Nonempty (U x) := by
      have hx := X.affineCover.covers x
      change x ∈ Set.range (X.affineCover.f (X.affineCover.idx x)).base at hx
      obtain ⟨z, hz⟩ := hx
      exact ⟨⟨x, ⟨z, hz⟩⟩⟩
    exact finite_birational_normal_isIso_on_affine hnormal f hf (U x) hV
  change isomorphisms Scheme f
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := isomorphisms Scheme) U hcover).mpr hlocal

end Negativity
