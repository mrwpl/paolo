import Negativity.RelativeNef

/-! Named, proof-free elaboration of the exact human Negativity Lemma target.
The theorem proof is held for mandatory human semantic review. -/

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The exact projective birational Negativity Lemma implication in `GOAL.md`.
This is a proposition declaration, not an assertion or proof of it. -/
def NegativityLemmaStatement : Prop :=
  ∀ {k : Type u} [Field k]
      {Y X : Scheme.{u}}
      (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
      [IsNormalVariety sY] [IsNormalVariety sX]
      (f : Y ⟶ X) (_hf_over : f ≫ sX = sY)
      [IsProjectiveMorphism f]
      (_hf_birational : IsBirationalMorphism f)
      (D : QWeilDivisor Y)
      (_hD_cartier : IsQCartier D)
      (_hD_nef : IsNefOver f (-D))
      (_hpush : EffectiveCycle (pushforwardCycle f D)),
    Effective D

#print NegativityLemmaStatement

end Negativity
