import Negativity.DegreeAssociatedPullbackTransition
import Negativity.DegreeNormalizedSigned

/-! The signed divisor coefficients are precisely the orders of actual
generator-change sections of the associated fractional-ideal sheaf. This
is the concrete sheaf-cocycle interpretation of the normalized degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- At every curve point, the divisor coefficient comes from the actual
regular-unit coefficient between a generic generator and a generator on a
chart through that point. The coefficient is first pulled back as a unit
germ at the curve's generic point, so this also covers curves contained in
the support of the ambient divisor. -/
theorem CartierPresentation.associatedOrderFrom_eq_actualSheafTransition
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    let η := genericPoint C
    let y := i.base c
    let W : Y.Opens := P.chart y₀ ⊓ P.chart y
    let hηy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
    ∃ a : Γ(Y, W), IsUnit a ∧
      (letI : Nonempty W := ⟨⟨i.base η, ⟨h₀, hηy⟩⟩⟩
       Y.germToFunctionField W a = P.equation y / P.equation y₀) ∧
      C.ord (regularGermImage i η W ⟨h₀, hηy⟩ a) c =
        P.associatedRationalSectionOrderFrom i y₀ h₀ c := by
  let η := genericPoint C
  let y := i.base c
  let hηy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
  obtain ⟨a, haUnit, haRatio, haPull⟩ :=
    P.exists_associated_transition_pullback i η y₀ y h₀ hηy
  refine ⟨a, haUnit, haRatio, ?_⟩
  rw [haPull]
  rfl

/-- Every coefficient of the constructed Weil divisor is the actual
normalized-curve order of a generator-change section of the associated
module sheaf. This supplies the rational-section-divisor characterization,
with no arbitrary degree oracle. -/
theorem CartierPresentation.associatedDivisorFrom_coefficient_of_actualSheafTransition
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    let η := genericPoint C
    let y := i.base c
    let W : Y.Opens := P.chart y₀ ⊓ P.chart y
    let hηy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
    ∃ a : Γ(Y, W), IsUnit a ∧
      (letI : Nonempty W := ⟨⟨i.base η, ⟨h₀, hηy⟩⟩⟩
       Y.germToFunctionField W a = P.equation y / P.equation y₀) ∧
      ((P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
        AlgebraicCycle C ℚ) c =
        (C.ord (regularGermImage i η W ⟨h₀, hηy⟩ a) c : ℚ) := by
  obtain ⟨a, hu, hrat, hord⟩ :=
    P.associatedOrderFrom_eq_actualSheafTransition i y₀ h₀ c
  refine ⟨a, hu, hrat, ?_⟩
  rw [P.associatedRationalSectionDivisorFrom_apply]
  exact_mod_cast hord.symm

/-- The coefficient witness also satisfies the defining equation for the
actual associated sheaf's local generators; this states the sheaf link
directly, rather than only naming a rational-function ratio. -/
theorem CartierPresentation.associatedDivisorFrom_coefficient_of_generatorChange
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    let η := genericPoint C
    let y := i.base c
    let W : Y.Opens := P.chart y₀ ⊓ P.chart y
    let hηy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
    letI : Nonempty W := ⟨⟨i.base η, ⟨h₀, hηy⟩⟩⟩
    ∃ a : Γ(Y, W), IsUnit a ∧
      (P.chartSectionLinearEquiv y inf_le_right a).1 =
        meromorphicSectionOfValue Y W (P.equation y₀)⁻¹ ∧
      ((P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
        AlgebraicCycle C ℚ) c =
        (C.ord (regularGermImage i η W ⟨h₀, hηy⟩ a) c : ℚ) := by
  let η := genericPoint C
  let y := i.base c
  let hηy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
  let W : Y.Opens := P.chart y₀ ⊓ P.chart y
  let hηW : i.base η ∈ W := ⟨h₀, hηy⟩
  letI : Nonempty W := ⟨⟨i.base η, hηW⟩⟩
  obtain ⟨a, haUnit, haRatio, haGenerator⟩ :=
    P.exists_associated_unit_transition y₀ y
      (W := W) inf_le_left inf_le_right
  have hspec : IsPullbackRegularUnitValue i η
      (P.equation y / P.equation y₀)
      (regularGermImage i η W hηW a) :=
    ⟨W, hηW, a, haUnit, haRatio, rfl⟩
  let hu := P.transition y y₀ (i.base η) hηy h₀
  have hvalue := (existsUnique_pullbackRegularUnitValue i η hu).unique
    (pullbackRegularUnitAt_spec i η _ hu) hspec
  have hpull : regularGermImage i η W hηW a =
      (P.transitionPullback i η y₀ y h₀ hηy)⁻¹ :=
    hvalue.symm.trans
      (P.associated_transition_pullback_eq_inverse i η y₀ y h₀ hηy)
  refine ⟨a, haUnit, haGenerator, ?_⟩
  rw [P.associatedRationalSectionDivisorFrom_apply, hpull]
  rfl

end Negativity
