import Negativity.DegreeSemanticGeometricResidueLinear

/-! Locality of the normalization stalk map after identifying its base
point with an actual point of the original curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u v w

private theorem cast_subtype_val
    {α : Type u} {F : α → Type v} {P : ∀ z, F z → Prop}
    {a b : α} (h : a = b) (s : {x : F a // P a x}) :
    (cast (congrArg (fun z => {x : F z // P z x}) h) s).1 =
      cast (congrArg F h) s.1 := by
  cases h
  rfl

theorem normalizeMap_stalkMap_at_fiber_isLocalHom
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
    let f := normalizeMap C
    let ψ : C.presheaf.stalk x.1 →+*
        (normalizeScheme C).presheaf.stalk y.1.1 := by
      let g := (f.stalkMap y.1.1).hom
      rw [y.2] at g
      exact g
    IsLocalHom ψ := by
  let f := normalizeMap C
  let g := (f.stalkMap y.1.1).hom
  haveI : IsLocalHom g := inferInstance
  let ψ : C.presheaf.stalk x.1 →+*
      (normalizeScheme C).presheaf.stalk y.1.1 := by
    let g := (f.stalkMap y.1.1).hom
    rw [y.2] at g
    exact g
  let p : {h : C.presheaf.stalk (f y.1.1) →+*
      (normalizeScheme C).presheaf.stalk y.1.1 // IsLocalHom h} :=
    ⟨g, inferInstance⟩
  let p' : {h : C.presheaf.stalk x.1 →+*
      (normalizeScheme C).presheaf.stalk y.1.1 // IsLocalHom h} :=
    cast (congrArg (fun z : C =>
      {h : C.presheaf.stalk z →+*
        (normalizeScheme C).presheaf.stalk y.1.1 // IsLocalHom h}) y.2) p
  have hcast : ψ = cast (congrArg (fun z : C =>
      C.presheaf.stalk z →+* (normalizeScheme C).presheaf.stalk y.1.1) y.2) g := by
    rfl
  have hp : p'.1 = cast (congrArg (fun z : C =>
      C.presheaf.stalk z →+* (normalizeScheme C).presheaf.stalk y.1.1) y.2) g := by
    exact cast_subtype_val
      (F := fun z : C => C.presheaf.stalk z →+*
        (normalizeScheme C).presheaf.stalk y.1.1)
      (P := fun _ h => IsLocalHom h) y.2 p
  have heq : ψ = p'.1 := hcast.trans hp.symm
  change IsLocalHom ψ
  exact heq.symm ▸ p'.2

theorem normalizationLocalBranch_stalkMap_isLocalHom
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
    let A := Γ(C, U)
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B' := integralClosure R K
    letI : Algebra A R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower A R K := functionField_isScalarTower C U x
    let q := (normalizationLocalBranchesEquiv C U hU x).symm y
    IsLocalHom ((algebraMap B' (Localization.AtPrime q.1.asIdeal)).comp
      (algebraMap R B')) := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B' := integralClosure R K
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  let q := (normalizationLocalBranchesEquiv C U hU x).symm y
  let f := normalizeMap C
  let ψ : R →+* (normalizeScheme C).presheaf.stalk y.1.1 := by
    let g := (f.stalkMap y.1.1).hom
    rw [y.2] at g
    exact g
  letI : IsLocalHom ψ := normalizeMap_stalkMap_at_fiber_isLocalHom C U x y
  let e := normalizationStalkLocalBranchNaturalEquiv C U hU x y
  haveI : IsLocalHom e := inferInstance
  haveI : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
  have hmap := normalizationStalkLocalBranchNaturalEquiv_stalkMap C U hU x y
  dsimp only at hmap ⊢
  exact hmap ▸ (inferInstance : IsLocalHom (e.toRingHom.comp ψ))

end Negativity
