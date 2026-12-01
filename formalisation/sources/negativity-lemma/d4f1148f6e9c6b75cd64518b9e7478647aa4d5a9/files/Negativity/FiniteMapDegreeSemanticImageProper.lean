import Negativity.FiniteMapDegreeSemanticImageIntegral

/-! A proper map remains proper after factorization through its
scheme-theoretic image. For contracted curves this applies after passing
to the fiber over the residue field, where the map is genuinely proper. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem proper_to_schemeTheoreticImage
    {C Y : Scheme.{u}} (f : C ⟶ Y) [IsProper f] :
    IsProper f.toImage := by
  have hcomp : IsProper (f.toImage ≫ f.imageι) := by
    rw [f.toImage_imageι]
    infer_instance
  exact IsProper.of_comp f.toImage f.imageι

end Negativity
