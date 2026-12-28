import RationalCurves.ParameterImage

/-! The scheme-theoretic image is integral, and every point of it
is attained. A closed point of this scheme remains closed in X. -/
open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem reduced_open {C X : Scheme.{u}} [IsIntegral C] (f : C ⟶ X) [IsProper f]
    (P : X → Prop) (W : X.Opens) (hne : ∃ a, f a ∈ W)
    (h : ∀ x ∈ W, x ∈ Set.range f → IsClosed ({x} : Set X) → P x) :
    IsIntegral f.image ∧ ∃ U : f.image.Opens, Nonempty U ∧
      ∀ x ∈ U, IsClosed ({x} : Set f.image) → P (f.imageι x) := by
  have : IsProper (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : IsProper f.toImage := IsProper.of_comp _ f.imageι
  have e (c : C) : f.imageι (f.toImage c) = f c := by
    rw [← Scheme.Hom.comp_apply,f.toImage_imageι]
  obtain ⟨a,ha⟩ := hne
  refine ⟨f.isIntegral_image,f.imageι ⁻¹ᵁ W,⟨⟨f.toImage a,?_⟩⟩,?_⟩
  · change f.imageι (f.toImage a) ∈ W
    rwa [e]
  intro x hx hc
  have hclosed := f.imageι.isClosedMap _ hc
  rw [Set.image_singleton] at hclosed
  apply h _ hx _ hclosed
  obtain ⟨c,rfl⟩ := f.toImage.surjective x
  exact ⟨c,(e c).symm⟩

end RationalCurves
