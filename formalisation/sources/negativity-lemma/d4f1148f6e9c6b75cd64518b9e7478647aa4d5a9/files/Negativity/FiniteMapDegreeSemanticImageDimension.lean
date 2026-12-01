import Negativity.FiniteMapDegreeSemanticImageSurjective
import Negativity.ProjectiveMapDominant

/-! The scheme-theoretic image of a proper map from an integral curve has
dimension at most one. A nonconstant image has dimension exactly one. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set

namespace Negativity

universe u

theorem proper_schemeTheoreticImage_krullDim_le_one
    {C Y : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ Y) [IsProper f]
    (hC : Order.krullDim C = 1) :
    Order.krullDim f.image ≤ 1 := by
  letI : IsIntegral f.image := integral_schemeTheoreticImage f
  letI : IsProper f.toImage := proper_to_schemeTheoreticImage f
  letI : PartialOrder f.image := specializationOrder f.image
  have hgen : f.toImage.base (genericPoint C) = genericPoint f.image :=
    map_genericPoint_of_isDominant f.toImage
  apply (Order.krullDim_le_one_iff_forall_isMin).mpr
  intro y hy
  change y ≠ genericPoint f.image at hy
  obtain ⟨x, hx⟩ := proper_to_schemeTheoreticImage_surjective f y
  have hxnon : x ≠ genericPoint C := by
    intro h
    apply hy
    rw [← hx, h, hgen]
  have hclosedx : IsClosed ({x} : Set C) :=
    isClosed_singleton_of_ne_genericPoint C hC x hxnon
  have hclosedy : IsClosed ({y} : Set f.image) := by
    have h := f.toImage.isClosedMap {x} hclosedx
    simpa only [Set.image_singleton, hx] using h
  intro z hzy
  have hz : z ∈ closure ({y} : Set f.image) := by
    rw [closure_singleton_eq_Iic]
    exact hzy
  rw [hclosedy.closure_eq] at hz
  exact le_of_eq hz.symm

theorem proper_schemeTheoreticImage_krullDim_eq_one_of_nonconstant
    {C Y : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ Y) [IsProper f]
    (hC : Order.krullDim C = 1)
    (hnonconstant : ∃ x : C, f.base x ≠ f.base (genericPoint C)) :
    Order.krullDim f.image = 1 := by
  letI : IsIntegral f.image := integral_schemeTheoreticImage f
  letI : PartialOrder f.image := specializationOrder f.image
  have hle := proper_schemeTheoreticImage_krullDim_le_one f hC
  obtain ⟨x, hx⟩ := hnonconstant
  have hneq : f.toImage.base x ≠ f.toImage.base (genericPoint C) := by
    intro h
    apply hx
    have h' := congrArg f.imageι.base h
    simpa only [← Scheme.Hom.comp_apply, f.toImage_imageι] using h'
  have hgen : f.toImage.base (genericPoint C) = genericPoint f.image :=
    map_genericPoint_of_isDominant f.toImage
  have hlt : f.toImage.base x < genericPoint f.image := by
    refine lt_of_le_of_ne le_top ?_
    simpa [hgen] using hneq
  exact le_antisymm hle ((Order.one_le_krullDim_iff).mpr
    ⟨f.toImage.base x, genericPoint f.image, hlt⟩)

end Negativity
