import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
A surjective local-ring homomorphism induces an isomorphism on residue fields.
This is the algebraic residue-field input for a closed subscheme immersion.
-/

noncomputable section

namespace Negativity

theorem residueFieldMap_surjective_of_surjective
    {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (IsLocalRing.ResidueField.map f) := by
  intro b
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨IsLocalRing.residue R r, (IsLocalRing.ResidueField.map_residue f r).symm⟩

theorem residueFieldMap_bijective_of_surjective
    {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Bijective (IsLocalRing.ResidueField.map f) :=
  ⟨RingHom.injective _, residueFieldMap_surjective_of_surjective f hf⟩

end Negativity
