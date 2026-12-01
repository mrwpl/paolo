import Negativity.DegreeSemanticPrincipalSingular
import Negativity.FiniteMapDegreeSemanticTransitionComp
import Negativity.DegreeAssociatedSigned

/-! The actual associated-sheaf rational-section coefficient at a point
above `x` is the order of the generic-field pullback of the coefficient
chosen at `x`. This needs no normality on the base curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem CartierPresentation.associatedOrder_comp_at_fiber
    {A B Y : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    [IsLocallyNoetherian A] [IsLocallyNoetherian B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (f : A ⟶ B) (i : B ⟶ Y)
    (hmap : f (genericPoint A) = genericPoint B)
    (x : B) (z : A) (hz : f z = x)
    (y₀ : Y)
    (h₀B : i.base (genericPoint B) ∈ P.chart y₀)
    (h₀A : (f ≫ i).base (genericPoint A) ∈ P.chart y₀) :
    let y₁ := i.base x
    let hB₁ : i.base (genericPoint B) ∈ P.chart y₁ :=
      P.generic_mem_chart_of_mem i x y₁ (P.mem_chart y₁)
    P.associatedRationalSectionOrderFrom (f ≫ i) y₀ h₀A z =
      A.ord (dominantFunctionFieldHom f hmap
        ((P.transitionPullback i (genericPoint B) y₀ y₁ h₀B hB₁)⁻¹)) z := by
  let y₁ := i.base x
  let hB₁ : i.base (genericPoint B) ∈ P.chart y₁ :=
    P.generic_mem_chart_of_mem i x y₁ (P.mem_chart y₁)
  have hA₁ : (f ≫ i).base (genericPoint A) ∈ P.chart y₁ := by
    apply P.generic_mem_chart_of_mem (f ≫ i) z y₁
    simpa only [Scheme.Hom.comp_apply, hz] using P.mem_chart y₁
  have hB₀ : i.base (f.base (genericPoint A)) ∈ P.chart y₀ := by
    simpa [hmap] using h₀B
  have hB₁' : i.base (f.base (genericPoint A)) ∈ P.chart y₁ := by
    simpa [hmap] using hB₁
  have htrans := P.transitionPullback_comp_dominant f i hmap
    (genericPoint A) y₀ y₁ hB₀ hB₁' h₀A hA₁
  have hfunctor :
      dominantFunctionFieldHom f hmap
          ((P.transitionPullback i (genericPoint B) y₀ y₁ h₀B hB₁)⁻¹) =
        (P.transitionPullback (f ≫ i) (genericPoint A) y₀ y₁ h₀A hA₁)⁻¹ := by
    rw [map_inv₀]
    simpa [hmap] using congrArg Inv.inv htrans
  dsimp only
  rw [hfunctor]
  unfold CartierPresentation.associatedRationalSectionOrderFrom
  simp only [Scheme.Hom.comp_apply, hz]
  rfl

end Negativity
