import Negativity.FiniteMapDegreeSemanticImageProper

/-! A proper morphism is surjective onto its scheme-theoretic image:
properness makes the topological image closed, so it equals the
underlying space of the closed image subscheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set

namespace Negativity

universe u

theorem proper_schemeTheoreticImage_range
    {C Y : Scheme.{u}} (f : C ⟶ Y) [IsProper f] :
    Set.range f.imageι.base = Set.range f.base := by
  have hclosed : IsClosed (Set.range f.base) := by
    simpa only [Set.image_univ] using f.isClosedMap Set.univ isClosed_univ
  rw [f.ker.range_subschemeι, f.support_ker, hclosed.closure_eq]

theorem proper_to_schemeTheoreticImage_surjective
    {C Y : Scheme.{u}} (f : C ⟶ Y) [IsProper f] :
    Function.Surjective f.toImage.base := by
  intro z
  have hz : f.imageι.base z ∈ Set.range f.imageι.base := ⟨z, rfl⟩
  rw [proper_schemeTheoreticImage_range f] at hz
  obtain ⟨c, hc⟩ := hz
  refine ⟨c, ?_⟩
  apply f.imageι.isEmbedding.injective
  rw [← Scheme.Hom.comp_apply, f.toImage_imageι]
  exact hc

end Negativity
