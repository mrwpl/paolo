import FanoThreefolds.PanelEPointCurveThreshold
import FanoThreefolds.PanelEPointCurveProductFourfold

open AlgebraicGeometry CategoryTheory MMP.Mori

universe u

namespace FanoThreefolds.PanelE

variable {k : Type u} [Field k]
  {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
  {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY]
  {W : Scheme.{u}} [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] {f : W ⟶ Y}
  {K D : Divisor Y} {Δ : QDivisor Y} {n l : ℕ} {a c : ℚ}
  {F : Fin l → MMP.Mori.PrimeDivisor W} {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} {j : Fin l}

/-- Every point of the distinguished prime maps to the complete base of the original divisor. -/
theorem singleTie_component_image_base
    (h : IsBasepointFreeTieBreaker sY n K Δ D a 1 f F aj pj rj j c) :
    f.base '' (F j).support ⊆ (D.baseLocus : Set Y) := by
  simpa only [one_nsmul] using
    positive_resolved_component_maps_into_base h.toIsBasepointFreeAdaptedResolution j h.pos_r

theorem singleTie_component_genericPoint_base
    (h : IsBasepointFreeTieBreaker sY n K Δ D a 1 f F aj pj rj j c) :
    f (F j).genericPoint ∈ (D.baseLocus : Set Y) :=
  singleTie_component_image_base h
    ⟨(F j).genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support _, rfl⟩

/-- If the complete base ideal of the divisor on the product is pulled back by `p`, the
entire closed prime maps into the original base on `X`. -/
theorem singleTie_component_original_base
    (h : IsBasepointFreeTieBreaker sY n K Δ D a 1 f F aj pj rj j c)
    {X : Scheme.{u}} (p : Y ⟶ X) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    [Stacks.Ample.IsInvertibleModule Y D.divisorialSheaf]
    (base : fixedCompleteBaseIdeal D.divisorialSheaf = (fixedCompleteBaseIdeal A).comap p) :
    Set.range ((F j).idealSheaf.subschemeι ≫ f ≫ p) ⊆ ((fixedCompleteBaseIdeal A).support : Set X) := by
  rintro _ ⟨z, rfl⟩
  have mem : (F j).idealSheaf.subschemeι z ∈ (F j).support := by
    change (F j).idealSheaf.subschemeι z ∈ ((F j).idealSheaf.support : Set W)
    rw [← (F j).idealSheaf.range_subschemeι]
    exact ⟨z, rfl⟩
  have hit : f ((F j).idealSheaf.subschemeι z) ∈ (D.baseLocus : Set Y) :=
    singleTie_component_image_base h ⟨_, mem, rfl⟩
  rw [productDatum_divisorial_base D h.isCartier, base, Scheme.IdealSheafData.support_comap] at hit
  exact hit

end FanoThreefolds.PanelE
