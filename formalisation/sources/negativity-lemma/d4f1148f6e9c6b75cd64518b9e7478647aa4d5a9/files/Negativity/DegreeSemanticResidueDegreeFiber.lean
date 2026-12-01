import Negativity.DegreeSemanticNormalizedParameterFactor

/-! The residue-field weight used in the normalization fiber sum is the
ordinary residue degree of the normalization morphism. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

private theorem residueDegree_eq_finrank_of_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) (y : X) (x : Y) (h : f y = x) :
    let ψ : Y.presheaf.stalk x →+* X.presheaf.stalk y := by
      let g := (f.stalkMap y).hom
      rw [h] at g
      exact g
    letI : IsLocalHom ψ := by
      cases h
      change IsLocalHom (f.stalkMap y).hom
      infer_instance
    letI : Algebra (Y.residueField x) (X.residueField y) :=
      (IsLocalRing.ResidueField.map ψ).toAlgebra
    Module.finrank (Y.residueField x) (X.residueField y) = f.residueDegree y := by
  cases h
  rfl

theorem normalizedCurve_residueFinrank_eq_residueDegree
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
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
    Module.finrank (IsLocalRing.ResidueField R)
      ((normalizeScheme C).residueField y.1.1) =
        f.residueDegree y.1.1 := by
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
  have hAlg :
      (Ideal.Quotient.algebraOfLiesOver
        (IsLocalRing.maximalIdeal N) (IsLocalRing.maximalIdeal R) :
          Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N)) =
        (IsLocalRing.ResidueField.map ψ).toAlgebra := by
    apply Algebra.algebra_ext
    intro a
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    rfl
  let a₀ : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N) :=
    Ideal.Quotient.algebraOfLiesOver
      (IsLocalRing.maximalIdeal N) (IsLocalRing.maximalIdeal R)
  let a₁ : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N) :=
    (IsLocalRing.ResidueField.map ψ).toAlgebra
  have hm : @Algebra.toModule _ _ _ _ a₀ = @Algebra.toModule _ _ _ _ a₁ :=
    congrArg (fun a : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N) =>
      @Algebra.toModule _ _ _ _ a) hAlg
  have hfinrank := congrArg
    (fun m : Module (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N) =>
      @Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N) _ _ m) hm
  change Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField N) = f.residueDegree y.1.1
  exact hfinrank.trans (residueDegree_eq_finrank_of_fiber f y.1.1 x.1 y.2)

end Negativity
