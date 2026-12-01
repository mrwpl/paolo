import Negativity.DegreeAssociatedSheafDegreeBridge

/-! The signed divisor coefficient is the order of the *actual pullback*
of an associated-sheaf generator-change unit section. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A local generator-change section of `O(D)` on the ambient scheme,
pulled along the curve morphism by `i.app`, computes each coefficient of
the signed rational-section divisor. This explicitly uses the genuine
inverse-image regular section, including when the curve is in `Supp(D)`. -/
theorem CartierPresentation.associatedDivisorFrom_coefficient_of_pulledSheafTransition
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    let η := genericPoint C
    let y := i.base c
    let W : Y.Opens := P.chart y₀ ⊓ P.chart y
    let hηy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
    let hηW : i.base η ∈ W := ⟨h₀, hηy⟩
    letI : Nonempty W := ⟨⟨i.base η, hηW⟩⟩
    letI : Nonempty (i ⁻¹ᵁ W) := ⟨⟨η, hηW⟩⟩
    ∃ a : Γ(Y, W), IsUnit a ∧
      (P.chartSectionLinearEquiv y inf_le_right a).1 =
        meromorphicSectionOfValue Y W (P.equation y₀)⁻¹ ∧
      ((P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
        AlgebraicCycle C ℚ) c =
        (C.ord (C.germToFunctionField (i ⁻¹ᵁ W) (i.app W a)) c : ℚ) := by
  let η := genericPoint C
  let y := i.base c
  let hηy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
  let W : Y.Opens := P.chart y₀ ⊓ P.chart y
  let hηW : i.base η ∈ W := ⟨h₀, hηy⟩
  letI : Nonempty W := ⟨⟨i.base η, hηW⟩⟩
  letI : Nonempty (i ⁻¹ᵁ W) := ⟨⟨η, hηW⟩⟩
  obtain ⟨a, haUnit, haGenerator, haOrd⟩ :=
    P.associatedDivisorFrom_coefficient_of_generatorChange i y₀ h₀ c
  refine ⟨a, haUnit, haGenerator, ?_⟩
  rw [regularGermImage_eq_germToFunctionField i η W hηW a] at haOrd
  exact haOrd

end Negativity
