import Negativity.DegreeSemanticZeroSchemeEffectiveBasis
import Negativity.DegreeSemanticAmbientPullbackOrderFromCoordinate

/-! The local dual-basis coordinate of a global section computes its
generic-stalk value, without a normality assumption. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

theorem globalSection_genericCoordinate_of_dualBasis
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (L : C.Modules) (s : Γ(L, ⊤)) {U : C.Opens}
    (b : Stacks.SheafOfModules.DualBasisOne C.sheaf.obj
      (structureSheafRing C.toRingedSpace).property L U)
    (x : C) (hx : x ∈ U) :
    letI : Nonempty U := ⟨⟨x, hx⟩⟩
    let a : Γ(C, U) :=
      evalAt L (dualBasisCoord L b) (L.presheaf.map (homOfLE le_top).op s)
    L.presheaf.germ ⊤ (genericPoint C) trivial s =
      C.germToFunctionField U a •
        Stacks.Divisors.toGenericStalk L x
          (L.presheaf.germ U x hx (dualBasisSection L b)) := by
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  let a : Γ(C, U) :=
    evalAt L (dualBasisCoord L b) (L.presheaf.map (homOfLE le_top).op s)
  have hsec : L.presheaf.map (homOfLE le_top).op s =
      a • dualBasisSection L b :=
    (smul_dualBasisSection b (L.presheaf.map (homOfLE le_top).op s)).symm
  have hη : genericPoint C ∈ U := Stacks.Divisors.genericPoint_mem_of_mem hx
  calc
    L.presheaf.germ ⊤ (genericPoint C) trivial s =
        L.presheaf.germ U (genericPoint C) hη
          (L.presheaf.map (homOfLE le_top).op s) := by
      exact (L.presheaf.germ_res_apply (homOfLE le_top) (genericPoint C) hη s).symm
    _ = L.presheaf.germ U (genericPoint C) hη (a • dualBasisSection L b) := by rw [hsec]
    _ = C.germToFunctionField U a •
        L.presheaf.germ U (genericPoint C) hη (dualBasisSection L b) := by
      rw [Scheme.Modules.germ_smul L hη]
    _ = C.germToFunctionField U a •
        Stacks.Divisors.toGenericStalk L x
          (L.presheaf.germ U x hx (dualBasisSection L b)) := by
      rw [Stacks.Divisors.toGenericStalk_germ hx hη]

end Negativity
