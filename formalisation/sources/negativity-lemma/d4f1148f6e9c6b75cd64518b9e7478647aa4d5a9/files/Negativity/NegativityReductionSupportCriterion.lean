import Negativity.NegativityReductionSupportCrossing
import Negativity.NegativityReductionCrossingCriterion

/-! The unresolved geometric premise can be stated purely as a topological
intersection: a contracted curve generically avoids the adjusted Cartier
support but meets that genuine support at a codimension-one curve point.
The local equation witness then follows from the local-ring map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

def HasAffinePrincipalBoundarySupportCrossing
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral X]
    (hnoeth : IsNoetherian Y)
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (n : ℕ) (P : CartierPresentation (n • D)) : Prop :=
  letI : IsNoetherian Y := hnoeth
  ∀ (U : X.Opens) (_hU : IsAffineOpen U) (hU0 : Nonempty U)
    (g : Γ(X, U)) (hg : g ≠ 0)
    (a b : ℕ) (_hb : 0 < b) (y : Y)
    (_hyU : y ∈ f ⁻¹ᵁ U)
    (_hyneg : ((D : AlgebraicCycle Y ℚ) y) < 0)
    (_hyexc : coheight (f.base y) ≠ 1),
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
        C.i.base c ∈ Q.effectiveSupport

theorem affinePrincipalBoundarySupportCrossing_implies_crossing
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral X]
    (hnoeth : IsNoetherian Y)
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (n : ℕ) (P : CartierPresentation (n • D))
    (hsupp : HasAffinePrincipalBoundarySupportCrossing hnoeth f hf D n P) :
    HasAffinePrincipalBoundaryCrossing hnoeth f hf D n P := by
  letI : IsNoetherian Y := hnoeth
  intro U hU hU0 g hg a b hb y hyU hyneg hyexc
  dsimp only
  intro heff hyzero
  obtain ⟨C, himage, havoid, c, hc, hmeet⟩ :=
    hsupp U hU hU0 g hg a b hb y hyU hyneg hyexc heff hyzero
  letI : IsIntegral C.C := C.integral
  let h : Y.functionField := birationalMorphism_functionFieldEquiv f hf
    (X.germToFunctionField U g)
  have hh : h ≠ 0 := birational_baseSection_rational_ne_zero f hf U g hg
  let Q := (P.nsmul b).addPrincipal (h ^ a) (pow_ne_zero a hh)
  obtain ⟨W, hcW, v, hv, hnotunit⟩ :=
    Q.exists_nonunit_pulled_localEquation_of_meets_effectiveSupport
      C.i c hmeet
  exact ⟨C, himage, havoid, c, hc, W, hcW, v, hv, hnotunit⟩

theorem effective_of_affine_principal_boundary_support_crossing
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
    (hsupp : HasAffinePrincipalBoundarySupportCrossing
      (normalVariety_isNoetherian sY) f hf D n P) :
    Effective D := by
  exact effective_of_affine_principal_boundary_crossing
    sY sX f hf D hD hnef hpush n hn P
    (affinePrincipalBoundarySupportCrossing_implies_crossing
      (normalVariety_isNoetherian sY) f hf D n P hsupp)

end Negativity
