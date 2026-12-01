import Negativity.NegativityReductionPrincipalTwist
import Negativity.DegreeCartierPowers
import Negativity.DegreeAssociatedSigned

/-! Clearing a rational principal-adjustment denominator by a positive
Cartier multiple.  Integer principal twisting preserves degree, and the
larger Cartier presentation has the expected tensor-power degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.nsmul_associatedNormalizedDegree
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (b : ℕ)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    (P.nsmul b).associatedNormalizedDegree i sC hC =
      b • P.associatedNormalizedDegree i sC hC := by
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  unfold CartierPresentation.associatedNormalizedDegree
  exact P.nsmul_associatedRationalSectionDegreeFrom b
    (normalizeMap C ≫ i) (normalizeMap C ≫ sC)
    ((normalizeMap C ≫ i).base (genericPoint (normalizeScheme C)))
    (P.mem_chart _)

/-- The presentation of `b • D + div(h^a)` has degree `b` times that of
`D`.  It realizes the denominator-cleared rational shift without introducing
a formal degree for any non-Cartier Weil part. -/
theorem CartierPresentation.nsmul_addPrincipal_pow_degree
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (b a : ℕ)
    (h : Y.functionField) (hh : h ≠ 0)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    ((P.nsmul b).addPrincipal (h ^ a) (pow_ne_zero a hh)).associatedNormalizedDegree
      i sC hC = b • P.associatedNormalizedDegree i sC hC := by
  rw [(P.nsmul b).addPrincipal_associatedNormalizedDegree
    (h ^ a) (pow_ne_zero a hh) i sC hC]
  exact P.nsmul_associatedNormalizedDegree b i sC hC

end Negativity
