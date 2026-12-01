import Negativity.DegreeEulerNormalizedIdentity
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafGeneral
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

/-!
On a proper integral curve carrying an ample invertible module, the actual
associated Cartier sheaf is a difference of two effective Cartier divisor
sheaves in the tensor sense of Stacks Tag 0AYM. No normality is required.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace Negativity

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory

universe u

theorem CartierPresentation.exists_effectiveCartier_tensor_difference
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (A : C.Modules) [Stacks.Ample.IsInvertibleModule C A]
    (hA : Scheme.Modules.IsAmple C A) :
    ∃ E E' : C.IdealSheafData,
      Stacks.Divisors.IsEffectiveCartierDivisor E ∧
      Stacks.Divisors.IsEffectiveCartierDivisor E' ∧
      Nonempty ((P.associatedModuleSheaf ⊗
        Stacks.Divisors.invertibleSheaf' E' : C.Modules) ≅
          Stacks.Divisors.invertibleSheaf' E) := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  letI : Stacks.Ample.IsInvertibleModule C P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  have hA' : Stacks.Ample.IsAmple C A :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple C A).2 hA
  obtain ⟨E, E', hE, hE', -, -, e⟩ :=
    AlgebraicGeometry.InvertibleSheafGeneral.exists_effectiveCartierDivisors_tensor_invertibleSheaf
      A hA' P.associatedModuleSheaf (E := ∅) (Set.finite_empty)
  exact ⟨E, E', hE, hE', e⟩

end Negativity
