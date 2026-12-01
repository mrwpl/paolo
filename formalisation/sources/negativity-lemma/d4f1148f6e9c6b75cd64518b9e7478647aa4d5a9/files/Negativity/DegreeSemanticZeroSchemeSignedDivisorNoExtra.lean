import Negativity.DegreeSemanticZeroSchemeSignedDivisor

/-! The signed tensor-divisor identity requires no separate tensor
invertibility hypothesis. The tensor product is invertible because both
factors are, using the Stacks/Mathlib invertibility spelling bridge. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem signed_meromorphicWeilDivisor_of_tensorIso_noExtra
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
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
    (u : MeromorphicSection C.sheaf N)
    (hs : IsRegularMeromorphicSection C.sheaf L s)
    (ht : IsRegularMeromorphicSection C.sheaf M t)
    (hu : IsRegularMeromorphicSection C.sheaf N u) :
    ∃ r : (Stacks.Chow.rationalFunctions C)ˣ,
      weilDivisorOfMeromorphicSection C L s hs +
          weilDivisorOfMeromorphicSection C M t ht =
        weilDivisorOfMeromorphicSection C N u hu + principalDivisor C r := by
  letI : Stacks.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  letI : Stacks.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property M :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property (Scheme.Modules.tensorObj L M) :=
    (Stacks.SheafOfModules.isInvertible_tensorSheaf
      C.sheaf.obj C.ringCatSheaf.property L M).toAlgebraicGeometry
  exact signed_meromorphicWeilDivisor_of_tensorIso L M N e s t u hs ht hu

end Negativity
