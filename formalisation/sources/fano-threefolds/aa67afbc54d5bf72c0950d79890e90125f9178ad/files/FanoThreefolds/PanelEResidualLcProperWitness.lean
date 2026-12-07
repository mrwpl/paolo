module

public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancy
import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison
import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy

public section

open AlgebraicGeometry CategoryTheory MMP.Mori

universe u

namespace FanoThreefolds.PanelE

/-- Replace the model of a divisor of discrepancy minus one by a proper model
with the same centre and with log discrepancy zero. -/
theorem exists_proper_logZero_sameCentre
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {s : X ⟶ Spec (.of k)} {n : ℕ} {K : Divisor X} {B : QDivisor X}
    (pair : IsPairWith s n K B) {D : DivisorOver k s} (disc : IsDiscrepancy s n K B D (-1)) :
    ∃ E : DivisorOver k s, E.center = D.center ∧
      MMP.Intersection.IsLogDiscrepancy s n B.toRDivisor E 0 := by
  letI : LocallyOfFiniteType s := pair.1.1.toLocallyOfFiniteType
  obtain ⟨E, same⟩ := MMP.Threefold.Bridges.exists_properDivisorOver_valuation_eq pair.1 D
  obtain ⟨a, ha⟩ := MMP.Positivity.IsPair.exists_isDiscrepancy pair.isPair pair.2.1 E.toDivisorOver
  have cen := MMP.Threefold.Mori.ModelIndependence.center_eq_of_valuation_eq pair.1 same
  obtain rfl : a = -1 :=
    MMP.Threefold.Mori.ModelIndependence.isDiscrepancy_eq_of_center_eq same cen ha disc
  refine ⟨E.toDivisorOver, ?_, (MMP.Threefold.Bridges.isLogDiscrepancy_iff_of_isDiscrepancy ha 0).2
    ⟨E.isProper, by norm_num⟩⟩
  apply SetLike.coe_injective
  rw [E.toDivisorOver.center_eq_closure_genericPoint, D.center_eq_closure_genericPoint, cen]

theorem LcCentre.discrepancy_neg_one_of_logZero
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {s : X ⟶ Spec (.of k)}
    {n : ℕ} {K : Divisor X} {B : QDivisor X} (pair : IsPairWith s n K B)
    {E : DivisorOver k s} (logZero : MMP.Intersection.IsLogDiscrepancy s n B.toRDivisor E 0) :
    IsDiscrepancy s n K B E (-1) := by
  obtain ⟨a, ha, one⟩ := MMP.Threefold.Bridges.exists_isDiscrepancy_of_isLogDiscrepancy
    pair.isPair pair.2.1 logZero
  have aeq : a = -1 := by exact_mod_cast (by linarith [one] : (a : ℝ) = -1)
  simpa only [aeq] using ha

end FanoThreefolds.PanelE
