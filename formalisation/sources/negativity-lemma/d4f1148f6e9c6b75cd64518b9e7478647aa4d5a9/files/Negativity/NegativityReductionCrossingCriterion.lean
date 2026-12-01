import Negativity.NegativityReductionBoundaryDegreeOpen
import Negativity.NegativityReductionBaseBoundary
import Negativity.NegativityReductionCoefficients
import Negativity.PushforwardSemanticNoetherian
import Negativity.RelativeNef

/-! The remaining geometric obligation for the local principal-boundary
proof of the Negativity Lemma. It asks for an actual contracted proper
integral curve whose generic image avoids the adjusted Cartier support,
and one codimension-one crossing point where the adjusted equation pulls
back to a nonunit stalk germ. The predicate does not yet require the curve
to meet the chosen boundary prime; no degree or nefness appears in it. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

def HasAffinePrincipalBoundaryCrossing
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral X]
    (hnoeth : IsNoetherian Y)
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (n : ℕ) (P : CartierPresentation (n • D)) : Prop :=
  letI : IsNoetherian Y := hnoeth
  ∀ (U : X.Opens) (hU : IsAffineOpen U) (hU0 : Nonempty U)
    (g : Γ(X, U)) (hg : g ≠ 0)
    (a b : ℕ) (hb : 0 < b) (y : Y)
    (hyU : y ∈ f ⁻¹ᵁ U)
    (hyneg : ((D : AlgebraicCycle Y ℚ) y) < 0)
    (hyexc : coheight (f.base y) ≠ 1),
    letI : Nonempty U := hU0
    let h : Y.functionField := birationalMorphism_functionFieldEquiv f hf
      (X.germToFunctionField U g)
    let hh : h ≠ 0 := birational_baseSection_rational_ne_zero f hf U g hg
    let Q := (P.nsmul b).addPrincipal (h ^ a) (pow_ne_zero a hh)
    (∀ z : Y, z ∈ f ⁻¹ᵁ U →
      0 ≤ ((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
        QWeilDivisor Y) : AlgebraicCycle Y ℚ) z)) →
    (((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
      QWeilDivisor Y) : AlgebraicCycle Y ℚ) y)) = 0 →
    ∃ C : ContractedCurve f,
      (∀ c : C.C, C.i.base c ∈ f ⁻¹ᵁ U) ∧
      ∃ havoid : Q.GenericImageAvoidsSupport C.i,
      ∃ c : C.C, coheight c = 1 ∧
        ∃ W : Y.Opens, ∃ hcW : C.i.base c ∈ W,
          ∃ v : Γ(Y, W),
            (letI : Nonempty W := ⟨⟨C.i.base c, hcW⟩⟩
             Y.germToFunctionField W v) = Q.equation (C.i.base c) ∧
            ¬ IsUnit (C.i.stalkMap c
              (Y.presheaf.germ W (C.i.base c) hcW v))

theorem effective_of_affine_principal_boundary_crossing
    {k : Type u} [Field k]
    {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (f : Y ⟶ X) [IsProjectiveMorphism f]
    (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y) (hD : IsQCartier D)
    (hnef : IsNefOver f (-D))
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (n : ℕ) (hn : 0 < n) (P : CartierPresentation (n • D))
    (hcross : HasAffinePrincipalBoundaryCrossing
      (normalVariety_isNoetherian sY) f hf D n P) :
    Effective D := by
  letI : IsNoetherian Y := normalVariety_isNoetherian sY
  let hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y) :=
    IsNormalVariety.integrallyClosed_stalk sY
  let hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x) :=
    IsNormalVariety.integrallyClosed_stalk sX
  by_contra hnotEff
  have hex : ∃ z : Y, ((D : AlgebraicCycle Y ℚ) z) < 0 := by
    have h : ∃ z : Y, ¬ 0 ≤ ((D : AlgebraicCycle Y ℚ) z) := by
      simpa [Effective] using hnotEff
    obtain ⟨z, hz⟩ := h
    exact ⟨z, lt_of_not_ge hz⟩
  obtain ⟨z, hzneg⟩ := hex
  obtain ⟨U, hU, hzU, _⟩ :=
    exists_isAffineOpen_mem_and_subset
      (show f.base z ∈ (⊤ : X.Opens) by trivial)
  letI : Nonempty U := ⟨⟨f.base z, hzU⟩⟩
  have hnegU : ∃ w : Y, f.base w ∈ U ∧
      ((D : AlgebraicCycle Y ℚ) w) < 0 := ⟨z, hzU, hzneg⟩
  obtain ⟨g, hg, a, b, hb, y, hyU, hyneg, heff, hyzero⟩ :=
    exists_affine_baseSection_denominator_cleared_boundary
      hnormalY f hf D n hn U hU hnegU
  have hyexc : coheight (f.base y) ≠ 1 :=
    (negative_coefficient_exceptional hnormalX f hf D hpush y hyneg).2
  obtain ⟨C, himage, havoid, c, hc, W, hcW, v, hv, hnotunit⟩ :=
    hcross U hU inferInstance g hg a b hb y hyU hyneg hyexc heff hyzero
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.sC := C.proper
  have hh : birationalMorphism_functionFieldEquiv f hf
      (X.germToFunctionField U g) ≠ 0 :=
    birational_baseSection_rational_ne_zero f hf U g hg
  have hpos : 0 < @qCartierAssociatedNormalizedDegree
      (X.residueField C.x) inferInstance Y C.C inferInstance inferInstance
      C.integral D hD C.i C.sC C.proper C.dimension_one := by
    exact @qCartierDegree_pos_of_cleared_principal_open_crossing
      (X.residueField C.x) inferInstance Y C.C inferInstance inferInstance
      C.integral hnormalY D hD n hn P b a hb
      (birationalMorphism_functionFieldEquiv f hf
        (X.germToFunctionField U g)) hh
      (f ⁻¹ᵁ U) heff C.i himage C.sC C.proper C.dimension_one
      havoid c hc W hcW v hv hnotunit
  have hnonpos := (isNefOver_neg_iff hnormalY f hD).mp hnef C
  exact (not_lt_of_ge hnonpos) hpos

end Negativity
