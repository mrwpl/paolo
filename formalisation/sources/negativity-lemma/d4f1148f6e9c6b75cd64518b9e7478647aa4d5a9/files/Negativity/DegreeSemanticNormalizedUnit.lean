import Negativity.DegreeSemanticUnitParameter
import Negativity.DegreeSemanticNormalizedParameterWeight

/-! A local unit contributes zero at every point of the intrinsic normalization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizedParameterWeightedLength_eq_zero_of_unit
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    {t : C.presheaf.stalk x.1}
    (ht : t ∉ IsLocalRing.maximalIdeal (C.presheaf.stalk x.1)) :
    normalizedParameterWeightedLength C U x y t = 0 := by
  let R := C.presheaf.stalk x.1
  let N := (normalizeScheme C).presheaf.stalk y.1.1
  let f := normalizeMap C
  let ψ : R →+* N := by
    let g := (f.stalkMap y.1.1).hom
    rw [y.2] at g
    exact g
  letI : Algebra R N := ψ.toAlgebra
  have hzero : Module.length N (N ⧸ Ideal.span {ψ t}) = 0 :=
    unitParameter_pullbackQuotient_length_zero R N ht
  dsimp only [normalizedParameterWeightedLength]
  change Module.length N (N ⧸ Ideal.span {ψ t}) * _ = 0
  rw [hzero, zero_mul]

end Negativity
