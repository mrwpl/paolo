import Negativity.DegreeSemanticZeroSchemeSectionOrderLength
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral

/-! The canonical section of an effective Cartier divisor has a nonzero
generic value, hence defines a regular meromorphic frame on an integral scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

theorem effectiveCartier_canonicalSection_genericFrame_injective
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    let L := Stacks.Divisors.modulesInvertibleSheaf E
    Function.Injective fun r : C.presheaf.stalk (genericPoint C) =>
      r • L.presheaf.germ ⊤ (genericPoint C) trivial
        (Stacks.Divisors.canonicalSection E) := by
  let L := Stacks.Divisors.modulesInvertibleSheaf E
  let s : Γ(L, ⊤) := Stacks.Divisors.canonicalSection E
  obtain ⟨U, hηU, -, ⟨b⟩⟩ :=
    exists_affineOpen_dualBasisOne_of_isInvertible L (U := ⊤) (genericPoint C) trivial
  letI : Nonempty (U : C.Opens) := ⟨⟨genericPoint C, hηU⟩⟩
  let a : Γ(C, U.1) :=
    evalAt L (dualBasisCoord L b) (L.presheaf.map (homOfLE le_top).op s)
  have hsmul : ∀ V : C.Opens, Function.Injective
      (fun r : Γ(C, V) =>
        r • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) := by
    intro V
    simpa only [Stacks.Divisors.canonicalSections_eval_top] using
      (injective_smul_res_of_isRegularSection L
        (Stacks.Divisors.canonicalSections E)
        (Stacks.Divisors.isRegularSection_canonicalSections E) V)
  have haReg : IsRegular a :=
    isRegular_evalAt_dualBasisOne L s hsmul b
  haveI : IsDomain Γ(C, U.1) := IsIntegral.component_integral U.1
  have ha : a ≠ 0 := isRegular_iff_ne_zero.mp haReg
  have haFF : C.germToFunctionField U.1 a ≠ 0 := by
    intro hzero
    apply ha
    exact (C.germToFunctionField_injective U.1) (by simpa using hzero)
  have haUnit : IsUnit (C.germToFunctionField U.1 a) :=
    isUnit_iff_ne_zero.mpr haFF
  have hb : Stacks.Divisors.IsStalkBasis L (genericPoint C)
      (L.presheaf.germ U.1 (genericPoint C) hηU (dualBasisSection L b)) :=
    effectiveCartier_dualBasis_stalkBasis L b (genericPoint C) hηU
  have hcoord := globalSection_genericCoordinate_of_dualBasis
    L s b (genericPoint C) hηU
  rw [Stacks.Divisors.toGenericStalk_germ hηU hηU] at hcoord
  have hglobal : Stacks.Divisors.IsStalkBasis L (genericPoint C)
      (L.presheaf.germ ⊤ (genericPoint C) trivial s) := by
    rw [hcoord]
    exact hb.smul_of_isUnit haUnit
  exact hglobal.injective

end Negativity
