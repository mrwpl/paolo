import Negativity.DegreeAssociatedSheafPullbackDegree
import Negativity.DegreeNormalizedSigned
import Negativity.NormalizationFiniteDimensionExact

/-! The normalized signed transition degree is computed by a divisor whose
coefficients are orders of actual pulled associated-sheaf generator changes. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The divisor used for normalized degree is the signed rational-section
divisor on the intrinsic finite normalization. -/
theorem CartierPresentation.associatedNormalizedDegree_eq_normalizedDivisorDegree
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
    letI : IsFinite (normalizeMap C) :=
      normalizeMap_isFinite_of_proper_curve k C sC hC
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    letI : IsNoetherian (normalizeScheme C) :=
      normalizeScheme_isNoetherian_of_proper_curve k C sC hC
    letI : IsProper (normalizeMap C ≫ sC) :=
      normalizeStructure_isProper_of_proper_curve k C sC hC
    let j := normalizeMap C ≫ i
    let y₀ := j.base (genericPoint (normalizeScheme C))
    P.associatedNormalizedDegree i sC hC =
      curveWeilDegree (normalizeMap C ≫ sC)
        (P.associatedRationalSectionDivisorFrom j y₀ (P.mem_chart y₀)) := by
  rfl

/-- At every point of the normalized curve, the signed rational-section
divisor coefficient is the order of the pullback by `j.app` of a regular
unit witnessing the change of two actual local generators of `O(D)`.
This remains valid when the original curve lies in the divisor support. -/
theorem CartierPresentation.normalizedDivisor_coefficient_of_pulledSheafTransition
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
    letI : IsFinite (normalizeMap C) :=
      normalizeMap_isFinite_of_proper_curve k C sC hC
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    letI : IsNoetherian (normalizeScheme C) :=
      normalizeScheme_isNoetherian_of_proper_curve k C sC hC
    let j := normalizeMap C ≫ i
    let y₀ := j.base (genericPoint (normalizeScheme C))
    ∀ c : normalizeScheme C,
      let η := genericPoint (normalizeScheme C)
      let y := j.base c
      let W : Y.Opens := P.chart y₀ ⊓ P.chart y
      let hηy := P.generic_mem_chart_of_mem j c y (P.mem_chart y)
      let hηW : j.base η ∈ W := ⟨P.mem_chart y₀, hηy⟩
      letI : Nonempty W := ⟨⟨j.base η, hηW⟩⟩
      letI : Nonempty (j ⁻¹ᵁ W) := ⟨⟨η, hηW⟩⟩
      ∃ a : Γ(Y, W), IsUnit a ∧
        (P.chartSectionLinearEquiv y inf_le_right a).1 =
          meromorphicSectionOfValue Y W (P.equation y₀)⁻¹ ∧
        ((P.associatedRationalSectionDivisorFrom j y₀ (P.mem_chart y₀) :
            QWeilDivisor (normalizeScheme C)) :
            AlgebraicCycle (normalizeScheme C) ℚ) c =
          ((normalizeScheme C).ord
            ((normalizeScheme C).germToFunctionField (j ⁻¹ᵁ W) (j.app W a)) c : ℚ) := by
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  dsimp only
  intro c
  exact P.associatedDivisorFrom_coefficient_of_pulledSheafTransition
    (normalizeMap C ≫ i)
    ((normalizeMap C ≫ i).base (genericPoint (normalizeScheme C)))
    (P.mem_chart _) c

end Negativity
