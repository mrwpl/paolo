import Negativity.DegreeNormalizedSigned
import Negativity.NormalizationFiniteDimensionExact
import Negativity.NormalizationChartStalk

/-! The signed degree candidate on a singular proper curve is independent
of every honest Cartier presentation and positive Q-Cartier index, using
the intrinsic finite normal one-dimensional normalization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_eq_of_sameDivisor
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (P Q : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    P.associatedNormalizedDegree i sC hC =
      Q.associatedNormalizedDegree i sC hC := by
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  let j := normalizeMap C ≫ i
  have h := P.associatedRationalSectionDegreeFrom_eq_of_sameDivisor
    hnormalY Q j (normalizeScheme_krullDim_eq_one C hC)
    (normalizeScheme_stalk_integrallyClosed C) (normalizeMap C ≫ sC)
    (j.base (genericPoint (normalizeScheme C)))
    (j.base (genericPoint (normalizeScheme C)))
    (P.mem_chart _) (Q.mem_chart _)
  simpa [CartierPresentation.associatedNormalizedDegree, j] using h

/-- The signed normalized degree divided by the positive Cartier index
does not depend on the index or chosen genuine Cartier presentation. -/
theorem qCartier_associatedNormalizedDegree_ratio_independent
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (P : CartierPresentation (n • D))
    (Q : CartierPresentation (m • D)) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    P.associatedNormalizedDegree i sC hC / (n : ℚ) =
      Q.associatedNormalizedDegree i sC hC / (m : ℚ) := by
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  let j := normalizeMap C ≫ i
  have h := qCartier_associatedDegree_ratio_independent
    hnormalY n m hn hm P Q j
    (normalizeScheme_krullDim_eq_one C hC)
    (normalizeScheme_stalk_integrallyClosed C) (normalizeMap C ≫ sC)
    (j.base (genericPoint (normalizeScheme C)))
    (j.base (genericPoint (normalizeScheme C)))
    (P.mem_chart _) (Q.mem_chart _)
  simpa [CartierPresentation.associatedNormalizedDegree, j] using h

end Negativity
