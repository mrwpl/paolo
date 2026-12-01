import Negativity.DegreeSemanticZeroSchemeSignedDivisorNoExtra
import Negativity.DegreeSemanticZeroSchemePrincipalBridge
import Negativity.DegreeSemanticZeroSchemeEffectiveDegreeIdentity

/-! Transport signed meromorphic divisor identities to rational weighted curve degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

def meromorphicQWeil {C : Scheme.{u}} [IsIntegral C]
    [IsLocallyNoetherian C] (L : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property L]
    (s : MeromorphicSection C.sheaf L)
    (hs : IsRegularMeromorphicSection C.sheaf L s) : QWeilDivisor C :=
  stacksWeilToQWeil (oldWeilToNew (weilDivisorOfMeromorphicSection C L s hs))

private theorem oldWeilToNew_add {C : Scheme.{u}}
    (D E : AlgebraicGeometry.WeilDivisor C) :
    oldWeilToNew (D + E) = oldWeilToNew D + oldWeilToNew E := by
  apply Subtype.ext
  ext Z
  rfl

private theorem stacksWeilToQWeil_add {C : Scheme.{u}}
    (D E : Stacks.Divisors.WeilDivisor C) :
    stacksWeilToQWeil (D + E) = stacksWeilToQWeil D + stacksWeilToQWeil E := by
  apply Subtype.ext
  ext x
  by_cases hx : Order.coheight x = 1
  · simp [Stacks.Chow.weilDivisorCoeff, stacksWeilToQWeil_apply, hx]
  · simp [Stacks.Chow.weilDivisorCoeff, stacksWeilToQWeil_apply, hx]

private theorem oldWeilToQWeil_add {C : Scheme.{u}}
    (D E : AlgebraicGeometry.WeilDivisor C) :
    stacksWeilToQWeil (oldWeilToNew (D + E)) =
      stacksWeilToQWeil (oldWeilToNew D) +
        stacksWeilToQWeil (oldWeilToNew E) := by
  rw [oldWeilToNew_add, stacksWeilToQWeil_add]

theorem signed_meromorphicCurveWeilDegree_of_tensorIso
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (L M N : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property L]
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property M]
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N]
    (e : Scheme.Modules.tensorObj L M ≅ N)
    (s : MeromorphicSection C.sheaf L)
    (t : MeromorphicSection C.sheaf M)
    (v : MeromorphicSection C.sheaf N)
    (hs : IsRegularMeromorphicSection C.sheaf L s)
    (ht : IsRegularMeromorphicSection C.sheaf M t)
    (hv : IsRegularMeromorphicSection C.sheaf N v) :
    curveWeilDegree sC (meromorphicQWeil L s hs) +
      curveWeilDegree sC (meromorphicQWeil M t ht) =
        curveWeilDegree sC (meromorphicQWeil N v hv) := by
  obtain ⟨r, hr⟩ :=
    signed_meromorphicWeilDivisor_of_tensorIso_noExtra L M N e s t v hs ht hv
  have h := congrArg
    (fun D : AlgebraicGeometry.WeilDivisor C =>
      curveWeilDegree sC (stacksWeilToQWeil (oldWeilToNew D))) hr
  simp only [oldWeilToQWeil_add, curveWeilDegree_add] at h
  rw [stacksPrincipalDivisor_curveWeilDegree_zero sC hC r, add_zero] at h
  exact h

end Negativity
