import Negativity.NegativityReductionBoundaryDegree

/-! Full-dimensional version of the principal-boundary degree implication.
The curve's generic image must lie in the open unit locus of the adjusted
Cartier equation; it need not equal the generic point of a divisor, which
would be impossible for a curve in dimensions above two. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem qCartierDegree_pos_of_cleared_principal_open_crossing
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral C]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (D : QWeilDivisor Y) (hD : IsQCartier D)
    (n : ℕ) (hn : 0 < n) (P : CartierPresentation (n • D))
    (b a : ℕ) (hb : 0 < b)
    (h : Y.functionField) (hh : h ≠ 0)
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V →
      0 ≤ ((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
        QWeilDivisor Y) : AlgebraicCycle Y ℚ) w))
    (i : C ⟶ Y) (himage : ∀ c : C, i.base c ∈ V)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (havoid : ((P.nsmul b).addPrincipal (h ^ a)
      (pow_ne_zero a hh)).GenericImageAvoidsSupport i)
    (c : C) (hc : coheight c = 1)
    (W : Y.Opens) (hcW : i.base c ∈ W) (v : Γ(Y, W))
    (hv : (letI : Nonempty W := ⟨⟨i.base c, hcW⟩⟩
      Y.germToFunctionField W v) =
        ((P.nsmul b).addPrincipal (h ^ a) (pow_ne_zero a hh)).equation
          (i.base c))
    (hcross : ¬ IsUnit (i.stalkMap c
      (Y.presheaf.germ W (i.base c) hcW v))) :
    0 < qCartierAssociatedNormalizedDegree D hD i sC hC := by
  let Q := (P.nsmul b).addPrincipal (h ^ a) (pow_ne_zero a hh)
  have hzero :
      letI : IsNoetherian C := noetherian_of_proper_over_field C sC
      Q.canonicalPullbackDivisor i havoid ≠ 0 := by
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    exact Q.canonicalPullbackDivisor_ne_zero_of_nonunit_crossing
      i havoid c hc W hcW v hv hcross
  have hQpos : 0 < (P.nsmul b).associatedNormalizedDegree i sC hC :=
    (P.nsmul b).associatedNormalizedDegree_pos_of_local_principal_boundary
      hnormalY (h ^ a) (pow_ne_zero a hh) V heffV
      i himage sC hC havoid hzero
  have hPpos : 0 < P.associatedNormalizedDegree i sC hC := by
    rw [P.nsmul_associatedNormalizedDegree b i sC hC,
      nsmul_eq_mul] at hQpos
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    exact (mul_pos_iff_of_pos_left hbq).mp hQpos
  rw [qCartierAssociatedNormalizedDegree_eq_presentation
    D hD i sC hC n hn P hnormalY]
  exact div_pos hPpos (by positivity)

end Negativity
