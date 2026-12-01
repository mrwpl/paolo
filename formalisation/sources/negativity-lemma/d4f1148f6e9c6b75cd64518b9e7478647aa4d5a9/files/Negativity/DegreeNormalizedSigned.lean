import Negativity.DegreeAssociatedSigned
import Negativity.DegreeNormalizedCech
import Negativity.NormalizationFiniteConsequences
import Negativity.DegreeProperCurveNoetherian

/-! The sign-correct transition degree candidate of the associated Cartier sheaf on
the intrinsic finite normalization of an arbitrary proper integral curve.
The remaining semantic theorem identifies the transition cocycle with the
pullback of the sheaf-level local trivialization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Signed normalized transition degree candidate of an honest Cartier presentation on a proper
integral curve. No normality or smoothness assumption is put on the curve;
the intrinsic normalization is finite over every field by the proved
finite-type normalization theorem. -/
def CartierPresentation.associatedNormalizedDegree
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) : ℚ := by
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  let j := normalizeMap C ≫ i
  exact P.associatedRationalSectionDegreeFrom j
    (normalizeMap C ≫ sC) (j.base (genericPoint (normalizeScheme C)))
    (P.mem_chart _)

/-- Choosing the image of the curve's generic point as the generic Cartier
chart recovers the original Čech divisor definition exactly. -/
theorem CartierPresentation.curveCechDivisor_eq_from_generic
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) :
    P.curveCechDivisor i =
      P.curveCechDivisorFrom i
        (i.base (genericPoint C)) (P.mem_chart _) := by
  ext c
  rfl

/-- The normalized signed transition degree candidate is the negative of the
earlier raw Čech-degree candidate. This is the sign prescribed by the
inverse-equation generators of the actual associated module sheaf. -/
theorem CartierPresentation.associatedNormalizedDegree_eq_neg_cech
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] [QuasiSeparatedSpace C]
    [IsFinite (normalizeMap C)] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    P.associatedNormalizedDegree i sC hC =
      -P.curveDegreeViaNormalization i sC := by
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  unfold associatedNormalizedDegree curveDegreeViaNormalization
  rw [P.associatedRationalSectionDegreeFrom_eq_neg]
  rw [P.curveCechDivisor_eq_from_generic]

end Negativity
