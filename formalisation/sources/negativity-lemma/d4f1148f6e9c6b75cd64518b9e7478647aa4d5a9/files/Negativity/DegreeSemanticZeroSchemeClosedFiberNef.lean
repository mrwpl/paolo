import Negativity.DegreeSemanticZeroSchemeClosedFiberEuler
import Negativity.DegreeSemanticClosedFiberEulerNefDef
import Negativity.FiniteMapDegreeSemanticClosedFiberNef

/-! Under conventional projectivity, the project's normalized Cartier
degree nef test is exactly the Euler degree test on actual embedded integral
curves in residue-field fibers. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem isNefOver_iff_closedFiberEuler_of_projective
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    {f : Y ⟶ X} [IsSeparated f] [LocallyOfFiniteType f]
    (hf : AlgebraicGeometry.IsProjective f)
    (D : QWeilDivisor Y) :
    IsNefOver f D ↔ IsNefOverClosedFiberEuler f D := by
  rw [isNefOver_iff_closedFiberCurves D]
  constructor
  · rintro ⟨hD, hdeg⟩
    refine ⟨hD, ?_⟩
    intro C hclosed
    letI : IsClosedImmersion C.toFiber := hclosed
    letI : IsIntegral C.C := C.integral
    letI : IsProper C.sC := C.proper
    letI : IsNoetherian C.C := C.isNoetherian
    intro n hn P
    have hEuler := P.associatedNormalizedDegree_eq_closedFiberEuler sY hf C
    dsimp only at hEuler ⊢
    rw [← hEuler]
    exact hdeg C hclosed n hn P
  · rintro ⟨hD, hdeg⟩
    refine ⟨hD, ?_⟩
    intro C hclosed
    letI : IsClosedImmersion C.toFiber := hclosed
    letI : IsIntegral C.C := C.integral
    letI : IsProper C.sC := C.proper
    letI : IsNoetherian C.C := C.isNoetherian
    intro n hn P
    have hEuler := P.associatedNormalizedDegree_eq_closedFiberEuler sY hf C
    rw [hEuler]
    exact hdeg C hclosed n hn P

end Negativity
