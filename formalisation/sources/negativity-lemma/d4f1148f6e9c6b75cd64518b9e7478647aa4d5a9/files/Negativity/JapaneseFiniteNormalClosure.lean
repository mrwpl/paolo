import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure

/-! A finite normal ambient extension for a finite field extension. -/

noncomputable section

namespace Negativity

universe u v

/-- Every finite field extension embeds in a finite normal extension
inside the algebraic closure of the base field. -/
theorem exists_finite_normal_ambient
    (F : Type u) (L : Type v)
    [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] :
    ∃ M : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F M ∧ Normal F M ∧ Nonempty (L →ₐ[F] M) := by
  let M := IntermediateField.normalClosure F L (AlgebraicClosure F)
  haveI : Algebra.IsAlgebraic F L := inferInstance
  let f : L →ₐ[F] AlgebraicClosure F :=
    Classical.choice <| IntermediateField.nonempty_algHom_of_adjoin_splits
      (fun x _ => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩)
      (IntermediateField.adjoin_univ F L)
  let h : L →ₐ[F] M :=
    (normalClosure.algHomEquiv F L (AlgebraicClosure F)).symm f
  exact ⟨M, inferInstance, inferInstance, ⟨h⟩⟩

end Negativity
