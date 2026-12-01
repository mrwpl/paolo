import Negativity.DegreeSemanticConstantMap
import Negativity.DegreeNormalizedSigned
import Negativity.DegreeQCartierNormalized

/-! Explicit constant-image degree-zero laws, including singular curves via
their intrinsic finite normalizations and rational Q-Cartier degrees. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.associatedDegree_zero_of_constantImage
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y : Y) (hconst : ∀ c : C, i.base c = y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y) :
    P.associatedRationalSectionDegreeFrom i sC y h₀ = 0 := by
  have hall : ∀ c : C, i.base c ∈ P.chart y := by
    intro c
    rw [hconst c]
    exact P.mem_chart y
  exact P.associatedDegree_zero_of_image_mem_chart i sC y hall

/-- The actual normalized signed cocycle degree of a Cartier divisor is
zero along any constant-image proper integral curve, even if that curve is
singular or lies in the support of the divisor. -/
theorem CartierPresentation.associatedNormalizedDegree_zero_of_constantImage
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (y : Y) (hconst : ∀ c : C, i.base c = y) :
    P.associatedNormalizedDegree i sC hC = 0 := by
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  let j := normalizeMap C ≫ i
  have hconst' : ∀ c : normalizeScheme C, j.base c = y := by
    intro c
    simpa [j] using hconst ((normalizeMap C).base c)
  have h₀ : j.base (genericPoint (normalizeScheme C)) ∈ P.chart y := by
    rw [hconst' (genericPoint (normalizeScheme C))]
    exact P.mem_chart y
  have h := P.associatedDegree_zero_of_constantImage j
    (normalizeMap C ≫ sC) y hconst' h₀
  unfold CartierPresentation.associatedNormalizedDegree
  dsimp only
  have hchart : ∀ z : Y, z = y →
      ∀ hz : j.base (genericPoint (normalizeScheme C)) ∈ P.chart z,
        P.associatedRationalSectionDegreeFrom j (normalizeMap C ≫ sC) z hz = 0 := by
    intro z hz hzz
    subst z
    exact h
  exact hchart _ (hconst' (genericPoint (normalizeScheme C))) (P.mem_chart _)

/-- The choice-independent rational Q-Cartier degree also vanishes on a
constant-image proper integral curve. -/
theorem qCartierAssociatedNormalizedDegree_zero_of_constantImage
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (hD : IsQCartier D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (y : Y) (hconst : ∀ c : C, i.base c = y) :
    qCartierAssociatedNormalizedDegree D hD i sC hC = 0 := by
  unfold qCartierAssociatedNormalizedDegree
  let n := Classical.choose hD
  let P : CartierPresentation (n • D) :=
    Classical.choice (Classical.choose_spec hD).2
  change P.associatedNormalizedDegree i sC hC / (n : ℚ) = 0
  rw [P.associatedNormalizedDegree_zero_of_constantImage i sC hC y hconst]
  simp

end Negativity
