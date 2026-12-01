import Negativity.NormalizationFiniteConsequences
import Negativity.NormalizationDimensionTransfer

/-! Dimension control for the intrinsic normalization of a proper integral
curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

/-- Every affine chart in the normalization diagram of a one-dimensional
integral scheme has ring dimension at most one. -/
theorem normalizationDiagram_krullDimLE_one
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) :
    Ring.KrullDimLE 1
      ((genericToScheme C).normalizationDiagram.obj (.op U)) := by
  by_cases hne : Nonempty U
  · letI : Nonempty U := hne
    let A := Γ(C, U)
    let S := Γ(Spec C.functionField, (genericToScheme C) ⁻¹ᵁ U)
    let e : S ≃+* C.functionField := genericSectionRingEquiv C U
    letI : Field S := (e.isField (Field.toIsField C.functionField)).toField
    letI : Algebra A S := ((genericToScheme C).app U).hom.toAlgebra
    letI : Ring.KrullDimLE 1 A := affineOpen_krullDimLE_one C hC U hU
    change Ring.KrullDimLE 1 (integralClosure A S)
    exact integralClosure_krullDimLE_one A S
  · have hbot : U = ⊥ := by
      apply le_antisymm
      · intro x hx
        exact False.elim (hne ⟨⟨x, hx⟩⟩)
      · exact bot_le
    subst U
    let A := Γ(C, ⊥)
    let S := Γ(Spec C.functionField, (genericToScheme C) ⁻¹ᵁ (⊥ : C.Opens))
    have hs : Subsingleton
        Γ(Spec C.functionField, (genericToScheme C) ⁻¹ᵁ (⊥ : C.Opens)) := by
      simpa using (inferInstance : Subsingleton Γ(Spec C.functionField, ⊥))
    letI : Subsingleton S := hs
    letI : Algebra A S := ((genericToScheme C).app ⊥).hom.toAlgebra
    letI : Subsingleton (integralClosure A S) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    change Ring.KrullDimLE 1 (integralClosure A S)
    rw [Ring.krullDimLE_iff, ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le

/-- The intrinsic normalization of a one-dimensional integral scheme has
Krull dimension at most one. -/
theorem normalizeScheme_krullDim_le_one
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (hC : Order.krullDim C = 1) :
    Order.krullDim (normalizeScheme C) ≤ 1 := by
  let f := genericToScheme C
  let 𝒰 := f.normalizationOpenCover
  let V : 𝒰.I₀ → f.normalization.Opens := fun i => (𝒰.f i).opensRange
  change Order.krullDim f.normalization ≤ 1
  rw [schemeKrullDim_eq_iSup_openCover V 𝒰.iSup_opensRange]
  apply iSup_le
  intro i
  let e := IsOpenImmersion.isoOfRangeEq (V i).ι (𝒰.f i) (by simp [V])
  rw [schemeKrullDim_eq_of_iso e]
  change Order.krullDim (Spec (f.normalizationDiagram.obj (.op i.1))) ≤ 1
  rw [specKrullDim_eq_ringKrullDim]
  exact (Ring.krullDimLE_iff).mp (normalizationDiagram_krullDimLE_one C hC i.1 i.2)

end Negativity
