import Negativity.JapaneseNormalPureCore

/-! Purely inseparable first, separable second decomposition of a finite
normal field extension. -/

noncomputable section

namespace Negativity

universe u v

/-- The fixed field of all automorphisms gives a finite purely inseparable
first stage of a finite normal extension, with a finite separable second
stage. -/
theorem finite_normal_fixedField_decomposition
    (F : Type u) (M : Type v)
    [Field F] [Field M] [Algebra F M]
    [FiniteDimensional F M] [Normal F M] :
    let P := IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M))
    FiniteDimensional F P ∧ IsPurelyInseparable F P ∧
      FiniteDimensional P M ∧ Algebra.IsSeparable P M := by
  let P := IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M))
  haveI : FiniteDimensional F P := inferInstance
  haveI : IsPurelyInseparable F P :=
    fixedField_top_isPurelyInseparable_of_normal F M
  haveI : FiniteDimensional P M := by
    exact Module.Finite.of_restrictScalars_finite F P M
  haveI : Finite (⊤ : Subgroup (M ≃ₐ[F] M)) := inferInstance
  haveI : IsGalois P M := by
    exact IsGalois.of_fixed_field M (⊤ : Subgroup (M ≃ₐ[F] M))
  haveI : Algebra.IsSeparable P M := by
    infer_instance
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end Negativity
