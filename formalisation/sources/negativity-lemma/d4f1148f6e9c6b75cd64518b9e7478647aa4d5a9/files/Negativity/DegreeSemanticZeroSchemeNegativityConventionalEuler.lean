import Negativity.DegreeSemanticZeroSchemeClosedFiberNef
import Negativity.NegativityLemmaConventionalProjective

/-! An additional conventional formulation of the proved Negativity Lemma:
relative nefness is tested by Euler degrees of the actual pulled invertible
sheaves on closed integral residue-field fiber curves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem negativityLemma_of_stacksProjective_eulerNef
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (f : Y ⟶ X) (hf_over : f ≫ sX = sY)
    (hf_projective : AlgebraicGeometry.IsProjective f)
    (hf_birational : IsBirationalMorphism f)
    (D : QWeilDivisor Y) (hD_cartier : IsQCartier D)
    (hD_nef : IsNefOverClosedFiberEuler f (-D))
    (hpush :
      letI : IsProjectiveMorphism f :=
        stacksProjective_isProjectiveMorphism sY f hf_projective
      EffectiveCycle (pushforwardCycle f D)) :
    Effective D := by
  letI : IsSeparated f := hf_projective.isSeparated
  letI : IsProper f := hf_projective.isProper
  letI : LocallyOfFiniteType f := inferInstance
  have hNef : IsNefOver f (-D) :=
    (isNefOver_iff_closedFiberEuler_of_projective sY hf_projective (-D)).2 hD_nef
  exact negativityLemma_of_stacksProjective sY sX f hf_over hf_projective
    hf_birational D hD_cartier hNef hpush

end Negativity
