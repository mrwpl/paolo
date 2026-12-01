import Negativity.DegreeSemanticGeometricResidueFinrank

/-! A normalized weighted local parameter contribution is its genuine
principal-quotient length times the finite residue-field degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizedParameterWeightedLength_toNat_eq_length_mul_residueFinrank
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    {t : C.presheaf.stalk x.1} (ht : t ≠ 0)
    (htmax : t ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk x.1)) :
    let R := C.presheaf.stalk x.1
    let N := (normalizeScheme C).presheaf.stalk y.1.1
    let f := normalizeMap C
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
    (normalizedParameterWeightedLength C U x y t).toNat =
      (Module.length N (N ⧸ Ideal.span {ψ t})).toNat *
        Module.finrank (IsLocalRing.ResidueField R)
          ((normalizeScheme C).residueField y.1.1) := by
  let R := C.presheaf.stalk x.1
  let N := (normalizeScheme C).presheaf.stalk y.1.1
  let f := normalizeMap C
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
  letI : Module.Finite (IsLocalRing.ResidueField R)
      ((normalizeScheme C).residueField y.1.1) :=
    normalizedCurve_residueField_finite_over_point_of_parameter
      k C sC hC U hU x y ht htmax
  have hres := Module.length_eq_finrank (IsLocalRing.ResidueField R)
    ((normalizeScheme C).residueField y.1.1)
  dsimp only [normalizedParameterWeightedLength]
  rw [ENat.toNat_mul, hres]
  simp only [ENat.toNat_natCast]
  rfl

end Negativity
