import RationalCurves.ConstantMapDegree

/-! Delete the closed image of the exceptional locus. A proper
nonconstant map out of an integral curve takes its generic point to
a nonclosed point. This works for inseparable maps as well. -/
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
namespace RationalCurves

variable {R X C : Scheme.{u}} [IsIntegral R]

theorem image_generic_not_closed (f : R ⟶ X) (hn : ∃ a b, f a ≠ f b) :
    ¬IsClosed ({f (genericPoint R)} : Set X) := by
  intro hc
  have h (x : R) : f x = f (genericPoint R) :=
    ((genericPoint_specializes x).map f.continuous).mem_closed hc rfl
  obtain ⟨a,b,hab⟩ := hn
  exact hab ((h a).trans (h b).symm)

theorem image_open (hR : topologicalKrullDim R = 1) (g : R ⟶ C) (f : C ⟶ X)
    [Surjective g] [UniversallyClosed g] [UniversallyClosed f]
    (hn : ∃ a b, f a ≠ f b) (U : R.Opens) (hu : genericPoint R ∈ U) :
    ∃ W : X.Opens, (∃ a, f a ∈ W) ∧
      ∀ a, f a ∈ W → IsClosed ({f a} : Set X) →
        ∃ z ∈ U, g z = a ∧ IsClosed ({a} : Set C) := by
  let h := g ≫ f
  have nc : ¬ IsClosed ({h (genericPoint R)} : Set X) := by
    apply image_generic_not_closed
    obtain ⟨a,b,hab⟩ := hn
    obtain ⟨y,rfl⟩ := g.surjective a
    obtain ⟨z,rfl⟩ := g.surjective b
    exact ⟨y,z,hab⟩
  have hiz (z : R) (hz : z ≠ genericPoint R) : IsClosed ({z} : Set R) :=
    CurveDegree.closed_off_generic hR hz
  refine ⟨⟨(h '' (U : Set R)ᶜ)ᶜ,(h.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩,
    ⟨g (genericPoint R),?_⟩,?_⟩
  · rintro ⟨z,hz,he⟩
    apply nc
    have hc := h.isClosedMap _ (hiz z (by rintro rfl; exact hz hu))
    change h z = h (genericPoint R) at he
    rwa [Set.image_singleton,he] at hc
  · intro a ha hc
    obtain ⟨z,rfl⟩ := g.surjective a
    refine ⟨z,Classical.byContradiction fun hz => ha ⟨z,hz,rfl⟩,rfl,?_⟩
    have hh := g.isClosedMap _ (hiz z (by rintro rfl; exact nc hc))
    rwa [Set.image_singleton] at hh

end RationalCurves
