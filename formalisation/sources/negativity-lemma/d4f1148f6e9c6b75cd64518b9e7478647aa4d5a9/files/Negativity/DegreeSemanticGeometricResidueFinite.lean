import Negativity.DegreeSemanticResidueFiniteFromWeight

/-! Residue extensions at actual normalization points above a nonzero
vanishing parameter are finite-dimensional over the original residue field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizedCurve_residueField_finite_over_point_of_parameter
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
    Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N) := by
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
  have htN : (algebraMap R N) t ∈ IsLocalRing.maximalIdeal N :=
    map_nonunit (algebraMap R N) t htmax
  have hweight := normalizedParameterWeightedLength_ne_top
    k C sC hC U hU x y ht
  change Module.length N (N ⧸ Ideal.span {(algebraMap R N) t}) *
    Module.length (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N) ≠ ⊤ at hweight
  exact residueField_finite_of_parameter_weight_ne_top R N t htN hweight

end Negativity
