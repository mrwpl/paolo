import Negativity.NegativityLemmaGenericCenter
import Negativity.ProjectivitySemanticStacksConventional

/-! The approved effectivity implication applies to a morphism projective in
the conventional Stacks projective-bundle sense. The remaining degree
interpretation question is independent of this projectivity bridge. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem negativityLemma_of_stacksProjective
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (f : Y ⟶ X) (hf_over : f ≫ sX = sY)
    (hf_projective : AlgebraicGeometry.IsProjective f)
    (hf_birational : IsBirationalMorphism f)
    (D : QWeilDivisor Y) (hD_cartier : IsQCartier D)
    (hD_nef : IsNefOver f (-D))
    (hpush :
      letI : IsProjectiveMorphism f :=
        stacksProjective_isProjectiveMorphism sY f hf_projective
      EffectiveCycle (pushforwardCycle f D)) :
    Effective D := by
  letI : IsProjectiveMorphism f :=
    stacksProjective_isProjectiveMorphism sY f hf_projective
  exact negativityLemmaStatement_proved sY sX f hf_over hf_birational
    D hD_cartier hD_nef hpush

end Negativity
