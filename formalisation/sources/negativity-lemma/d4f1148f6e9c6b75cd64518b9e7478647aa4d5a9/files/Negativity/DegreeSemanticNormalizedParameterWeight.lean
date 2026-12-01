import Negativity.DegreeSemanticGeometricStalkWeighted

/-! Genuine weighted local intersection contribution at a point of the
intrinsic normalization of an integral curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

noncomputable def normalizedParameterWeightedLength
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    (t : C.presheaf.stalk x.1) : ℕ∞ := by
  let f := normalizeMap C
  let R := C.presheaf.stalk x.1
  let N := (normalizeScheme C).presheaf.stalk y.1.1
  let ψ : R →+* N := by
    let g := (f.stalkMap y.1.1).hom
    rw [y.2] at g
    exact g
  letI : Algebra R N := ψ.toAlgebra
  letI : IsLocalHom ψ := normalizeMap_stalkMap_at_fiber_isLocalHom C U x y
  letI : IsLocalHom (algebraMap R N) := by
    change IsLocalHom ψ
    infer_instance
  letI : (IsLocalRing.maximalIdeal N).LiesOver
      (IsLocalRing.maximalIdeal R) :=
    ⟨(((IsLocalRing.local_hom_TFAE (algebraMap R N)).out
      1 5 rfl rfl).mp inferInstance).symm⟩
  letI : Algebra (IsLocalRing.ResidueField R)
      ((normalizeScheme C).residueField y.1.1) :=
    Ideal.Quotient.algebraOfLiesOver
      (IsLocalRing.maximalIdeal N) (IsLocalRing.maximalIdeal R)
  exact Module.length N (N ⧸ Ideal.span {ψ t}) *
    Module.length (IsLocalRing.ResidueField R)
      ((normalizeScheme C).residueField y.1.1)

end Negativity
