import FanoThreefolds.APIGenusEightConstructionUnit15

namespace FanoThreefolds.PanelE.GenusNine
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (samePresentation samePresentation_apply)

/-- Two surjective algebraic presentations with the same kernel give an
equivalence that compares the images of every element of the presenting ring. -/
theorem exists_presentation_equiv {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : RingHom.ker f = RingHom.ker g) :
    ∃ e : B ≃+* C, ∀ a : A, e (f a) = g a :=
  ⟨samePresentation f g hf hg h, samePresentation_apply f g hf hg h⟩

end FanoThreefolds.PanelE.GenusNine
