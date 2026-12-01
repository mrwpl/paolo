import Negativity.DegreeEulerClosedFiberInvertible
import Negativity.DegreeSemanticAmbientPullbackInvertible
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafGeneral
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

/-!
On an embedded contracted curve in a residue-field fiber of a conventional
projective morphism, every actual invertible module is a tensor difference of
two effective Cartier divisor sheaves. In particular this applies to the
pullback of the ambient Cartier associated sheaf, even if the curve lies in
the ambient divisor support.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace Negativity

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory

universe u

theorem exists_effectiveCartier_tensor_difference_closedFiber
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    {f : Y ⟶ X} (hf : AlgebraicGeometry.IsProjective f)
    (C : ContractedCurve f) [IsClosedImmersion C.toFiber]
    (N : C.C.Modules) [Stacks.Ample.IsInvertibleModule C.C N] :
    ∃ E E' : C.C.IdealSheafData,
      Stacks.Divisors.IsEffectiveCartierDivisor E ∧
      Stacks.Divisors.IsEffectiveCartierDivisor E' ∧
      Nonempty ((N ⊗ Stacks.Divisors.invertibleSheaf' E' : C.C.Modules) ≅
        Stacks.Divisors.invertibleSheaf' E) := by
  letI : IsNoetherian C.C :=
    @noetherian_of_proper_over_field (X.residueField C.x)
      inferInstance C.C C.sC C.proper
  obtain ⟨A, hA, hAmp⟩ :=
    stacksProjective_exists_ampleInvertible_on_closedFiberCurve sY hf C
  letI : Stacks.Ample.IsInvertibleModule C.C A := hA
  have hA' : Stacks.Ample.IsAmple C.C A :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple C.C A).2 hAmp
  obtain ⟨E, E', hE, hE', -, -, e⟩ :=
    AlgebraicGeometry.InvertibleSheafGeneral.exists_effectiveCartierDivisors_tensor_invertibleSheaf
      A hA' N (E := ∅) (Set.finite_empty)
  exact ⟨E, E', hE, hE', e⟩

theorem CartierPresentation.exists_effectiveCartier_tensor_difference_closedFiber
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    {f : Y ⟶ X} (hf : AlgebraicGeometry.IsProjective f)
    (C : ContractedCurve f) [IsClosedImmersion C.toFiber]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    ∃ E E' : C.C.IdealSheafData,
      Stacks.Divisors.IsEffectiveCartierDivisor E ∧
      Stacks.Divisors.IsEffectiveCartierDivisor E' ∧
      Nonempty ((((Scheme.Modules.pullback C.i).obj P.associatedModuleSheaf ⊗
        Stacks.Divisors.invertibleSheaf' E' : C.C.Modules) ≅
          Stacks.Divisors.invertibleSheaf' E)) := by
  letI : Stacks.Ample.IsInvertibleModule C.C
      ((Scheme.Modules.pullback C.i).obj P.associatedModuleSheaf) :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible C.i
  exact Negativity.exists_effectiveCartier_tensor_difference_closedFiber sY hf C
    ((Scheme.Modules.pullback C.i).obj P.associatedModuleSheaf)

end Negativity
