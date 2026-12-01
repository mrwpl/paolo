import Negativity.ConnectedFibersIdempotentNaturality
import Negativity.ConnectedFibersFormalTopology

/-!
Transport a clopen partition through an actual homeomorphism of underlying
scheme spaces. This is used for nilpotent thickenings of one closed fiber.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

noncomputable def homeomorphicImageOpen {A B : Scheme.{u}} (g : A ⟶ B)
    (hg : IsHomeomorph g) (U : A.Opens) : B.Opens :=
  ⟨g '' (U : Set A), hg.isOpenMap _ U.isOpen⟩

theorem preimage_homeomorphicImageOpen {A B : Scheme.{u}} (g : A ⟶ B)
    (hg : IsHomeomorph g) (U : A.Opens) :
    g ⁻¹ᵁ homeomorphicImageOpen g hg U = U := by
  ext a
  simp [homeomorphicImageOpen, hg.injective.eq_iff]

theorem homeomorphicImageOpen_disj {A B : Scheme.{u}} (g : A ⟶ B)
    (hg : IsHomeomorph g) (U V : A.Opens) (hdisj : U ⊓ V = ⊥) :
    homeomorphicImageOpen g hg U ⊓ homeomorphicImageOpen g hg V = ⊥ := by
  apply SetLike.ext'
  change (g '' (U : Set A)) ∩ (g '' (V : Set A)) = ∅
  rw [← Set.image_inter hg.injective]
  have hsets : (U : Set A) ∩ (V : Set A) = ∅ := by
    simpa using congrArg (fun W : A.Opens => (W : Set A)) hdisj
  rw [hsets, Set.image_empty]

theorem homeomorphicImageOpen_cover {A B : Scheme.{u}} (g : A ⟶ B)
    (hg : IsHomeomorph g) (U V : A.Opens) (hcover : U ⊔ V = ⊤) :
    homeomorphicImageOpen g hg U ⊔ homeomorphicImageOpen g hg V = ⊤ := by
  apply SetLike.ext'
  change (g '' (U : Set A)) ∪ (g '' (V : Set A)) = Set.univ
  rw [← Set.image_union]
  have hsets : (U : Set A) ∪ (V : Set A) = Set.univ := by
    simpa using congrArg (fun W : A.Opens => (W : Set A)) hcover
  rw [hsets, Set.image_univ]
  exact hg.surjective.range_eq

/-- A triangle of scheme maps transports the same clopen open along both
homeomorphic horizontal maps. -/
theorem preimage_homeomorphicImageOpen_triangle
    {A B C : Scheme.{u}} (a : A ⟶ B) (b : A ⟶ C) (g : B ⟶ C)
    (ha : IsHomeomorph a) (hb : IsHomeomorph b)
    (htriangle : a ≫ g = b) (U : A.Opens) :
    g ⁻¹ᵁ homeomorphicImageOpen b hb U =
      homeomorphicImageOpen a ha U := by
  ext y
  obtain ⟨x, rfl⟩ := ha.surjective y
  have hpoint : g (a x) = b x := by
    simpa only [← Scheme.Hom.comp_apply] using congrArg (fun k : A ⟶ C => k x) htriangle
  change (g (a x) ∈ b '' (U : Set A)) ↔ (a x ∈ a '' (U : Set A))
  rw [hpoint]
  simp [ha.injective.eq_iff, hb.injective.eq_iff]

end Negativity
