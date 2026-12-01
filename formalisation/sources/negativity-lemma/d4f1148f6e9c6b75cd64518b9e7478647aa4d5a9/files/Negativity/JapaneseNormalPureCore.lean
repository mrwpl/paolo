import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! The fixed field of all automorphisms of a finite normal extension is
purely inseparable over the base. -/

noncomputable section

namespace Negativity

universe u v

/-- For a finite normal extension `M/F`, the fixed field of `Gal(M/F)`
is purely inseparable over `F`. -/
theorem fixedField_top_isPurelyInseparable_of_normal
    (F : Type u) (M : Type v)
    [Field F] [Field M] [Algebra F M]
    [FiniteDimensional F M] [Normal F M] :
    IsPurelyInseparable F
      (IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M))) := by
  let P : IntermediateField F M :=
    IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M))
  let S : IntermediateField F M := separableClosure F M
  haveI : IsGalois F S := separableClosure.isGalois F M
  haveI : FiniteDimensional F S := inferInstance
  refine ⟨inferInstance, ?_⟩
  intro x hxsep
  have hsepM : IsSeparable F (x : M) := by
    exact hxsep.map P.val P.val.injective
  let sx : S := ⟨x, mem_separableClosure_iff.mpr hsepM⟩
  have hsfixed : sx ∈ IntermediateField.fixedField
      (⊤ : Subgroup (S ≃ₐ[F] S)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    apply (algebraMap S M).injective
    have hP : (σ.liftNormal M) (x : M) = x := by
      exact (IntermediateField.mem_fixedField_iff (H :=
        (⊤ : Subgroup (M ≃ₐ[F] M))) (x : M)).mp x.property _ (by simp)
    simpa [sx] using (σ.liftNormal_commutes M sx).symm.trans hP
  have hsbot : sx ∈ (⊥ : IntermediateField F S) := by
    simpa only [IsGalois.fixedField_top] using hsfixed
  obtain ⟨a, ha⟩ := hsbot
  refine ⟨a, ?_⟩
  apply (algebraMap P M).injective
  simpa [sx, IsScalarTower.algebraMap_apply] using congrArg (algebraMap S M) ha

end Negativity
