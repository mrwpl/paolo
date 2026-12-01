import Negativity.FiniteMapDegreeSemanticProperCurve
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! A quasi-compact map from an integral scheme has integral
scheme-theoretic image. The key section injection is local on the
affine basis pulled back from the ambient target. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem toImage_app_injective_all
    {C Y : Scheme.{u}} (f : C ⟶ Y) [QuasiCompact f]
    (U : f.image.Opens) : Function.Injective (f.toImage.app U).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine f.image.IsSheaf.section_ext fun x hx ↦ ?_
  obtain ⟨W, hW, hxV, hVU⟩ :=
    (Y.isBasis_affineOpens.of_isInducing f.imageι.isEmbedding.isInducing).exists_subset_of_mem_open
      hx U.isOpen
  obtain ⟨W', hW', hW'W⟩ := hW
  obtain ⟨V, hV, hVW'⟩ := hW'
  subst W
  subst W'
  refine ⟨f.imageι ⁻¹ᵁ V, hVU, hxV, f.toImage_app_injective ⟨V, hV⟩ ?_⟩
  rw [← ConcreteCategory.comp_apply, f.toImage.naturality]
  simp [hs]

theorem integral_schemeTheoreticImage
    {C Y : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ Y) [QuasiCompact f] : IsIntegral f.image := by
  constructor
  · exact Nonempty.map f.toImage inferInstance
  intro U hU
  have hnon : (U : Set f.image).Nonempty := by
    let ⟨x⟩ := ‹Nonempty U›
    exact ⟨x.1, x.2⟩
  obtain ⟨x, hx⟩ := f.toImage.denseRange.exists_mem_open U.isOpen hnon
  letI : Nonempty (f.toImage ⁻¹ᵁ U) := ⟨⟨x, hx⟩⟩
  haveI : IsDomain Γ(C, f.toImage ⁻¹ᵁ U) :=
    IsIntegral.component_integral (f.toImage ⁻¹ᵁ U)
  exact (toImage_app_injective_all f U).isDomain _

end Negativity
