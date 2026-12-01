import Negativity.PushforwardSemanticFiniteCoefficient

/-! The approved effectivity implication in the finite birational case.
This identifies the genuinely exceptional, non-finite locus as the remaining
geometric issue; nefness and Cartierness are unnecessary for finite maps. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem effective_of_pushforward_effective_finite
    {k : Type u} [Field k]
    {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) [IsFinite f]
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D)) :
    Effective D := by
  intro y
  let V : X.Opens := by
    letI : IsOpenImmersion (X.affineCover.f (X.affineCover.idx (f.base y))) :=
      X.affineCover.map_prop (X.affineCover.idx (f.base y))
    exact (X.affineCover.f (X.affineCover.idx (f.base y))).opensRange
  letI : IsOpenImmersion (X.affineCover.f (X.affineCover.idx (f.base y))) :=
    X.affineCover.map_prop (X.affineCover.idx (f.base y))
  have hV : IsAffineOpen V :=
    isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx (f.base y)))
  have hyV : f.base y ∈ V := X.affineCover.covers (f.base y)
  haveI : Nonempty V := by
    change f.base y ∈ Set.range (X.affineCover.f (X.affineCover.idx (f.base y))).base at hyV
    obtain ⟨z, hz⟩ := hyV
    exact ⟨⟨f.base y, ⟨z, hz⟩⟩⟩
  have hcoeff := finite_birational_pushforward_apply_on_affine
    (IsNormalVariety.integrallyClosed_stalk (sX := sX)) f hf V hV D y hyV
  rw [← hcoeff]
  exact hpush (f.base y)

end Negativity
