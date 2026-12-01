import Negativity.NormalizationFiniteFibers

/-! The actual intrinsic-normalization fiber over a proper curve point is
finite independently of any parameter chosen at that point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizedCurveFiber_finite
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (x : U) :
    Finite {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} := by
  let f := normalizeMap C
  have hset : Set.Finite (f ⁻¹' {x.1}) :=
    normalizeMap_finite_preimage_singleton k C sC hC x.1
  haveI : Finite {z : normalizeScheme C // f z = x.1} := by
    change Finite ↑(f ⁻¹' {x.1})
    exact hset.to_subtype
  let g : {y : f ⁻¹ᵁ U // f y.1 = x.1} →
      {z : normalizeScheme C // f z = x.1} :=
    fun y => ⟨y.1.1, y.2⟩
  exact Finite.of_injective g (by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : {z : normalizeScheme C // f z = x.1} => z.1) h)

end Negativity
