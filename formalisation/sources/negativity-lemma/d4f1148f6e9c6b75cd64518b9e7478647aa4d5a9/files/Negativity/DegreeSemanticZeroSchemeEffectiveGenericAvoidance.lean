import Negativity.DegreeSemanticZeroSchemeCanonicalOrder
import Negativity.DegreeSemanticZeroSchemeSupport

/-! An effective Cartier divisor does not contain the generic point of an
integral scheme. The proof uses its actual canonical section and a local
dual-basis coordinate, avoiding a broad divisor-class import. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

theorem effectiveCartier_genericPoint_notMem_support
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    genericPoint C ∉ (E.support : Set C) := by
  let L := Stacks.Divisors.modulesInvertibleSheaf E
  let s : Γ(L, ⊤) := Stacks.Divisors.canonicalSection E
  let η : C := genericPoint C
  obtain ⟨U, hηU, -, ⟨b⟩⟩ :=
    exists_affineOpen_dualBasisOne_of_isInvertible L (U := ⊤) η trivial
  letI : Nonempty (U : C.Opens) := ⟨⟨η, hηU⟩⟩
  let a : Γ(C, U.1) :=
    evalAt L (dualBasisCoord L b) (L.presheaf.map (homOfLE le_top).op s)
  have hcoord := globalSection_genericCoordinate_of_dualBasis L s b η hηU
  have hv := effectiveCartier_canonicalSection_genericFrame_injective E
  change Function.Injective (fun r : C.presheaf.stalk η =>
    r • L.presheaf.germ ⊤ η trivial s) at hv
  change L.presheaf.germ ⊤ η trivial s =
    C.germToFunctionField U.1 a •
      Stacks.Divisors.toGenericStalk L η
        (L.presheaf.germ U.1 η hηU (dualBasisSection L b)) at hcoord
  have hv_ne : L.presheaf.germ ⊤ η trivial s ≠ 0 := by
    intro hzero
    have h10 : (1 : C.presheaf.stalk η) = 0 := hv (by simp [hzero])
    exact one_ne_zero h10
  have ha : a ≠ 0 := by
    intro hzero
    apply hv_ne
    rw [hcoord, hzero, map_zero, zero_smul]
  have hat : (C.presheaf.germ U.1 η hηU).hom a ≠ 0 := by
    intro hzero
    apply ha
    exact germ_injective_of_isIntegral C η hηU (by simpa using hzero)
  have hU : E.ideal U = Ideal.span {a} := by
    rw [← Stacks.Divisors.zeroScheme_canonicalSection' E]
    exact zeroScheme_ideal_eq_span_evalAt L s U b
  have hstalk : IdealSheafData.stalk E η =
      Ideal.span {(C.presheaf.germ U.1 η hηU).hom a} :=
    idealSheaf_stalk_eq_span_of_affineEquation E U η hηU a hU
  have htop : IdealSheafData.stalk E η = ⊤ := by
    rw [hstalk]
    exact Ideal.span_singleton_eq_top.mpr (isUnit_iff_ne_zero.mpr hat)
  exact (Stacks.Divisors.stalk_eq_top_iff_notMem_support E η).mp htop

end Negativity
