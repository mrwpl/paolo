import FanoThreefolds.NativeGenusTenExistenceElimination
import FanoThreefolds.NativeGenusTenExistenceModel
import FanoThreefolds.NativeGenusTenConstructionSmoothFlag

open MvPolynomial
open FanoThreefolds.PanelE.API20261208.GenusEight
open FanoThreefolds.PanelE.GenusTen.Adjoint
universe u
namespace FanoThreefolds.PanelE.GenusTen.Existence
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

def entries (k : Type u) [Field k] (i : Fin 6) : Fin 14 → MvPolynomial Vars.{u} k :=
  chartVector i (fun j => MvPolynomial.X (ULift.up j))

variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]

theorem entries_map (i : Fin 6) (j : Fin 14) :
    MvPolynomial.map (algebraMap k K) (entries k i j) = entries K i j := by
  let μ : MvPolynomial Vars.{u} k →+* MvPolynomial Vars.{u} K :=
    MvPolynomial.map (algebraMap k K)
  let y : Fin 5 → MvPolynomial Vars.{u} k := fun t => MvPolynomial.X (ULift.up t)
  have hx : μ ∘ y = (fun t => MvPolynomial.X (ULift.up t)) :=
    funext fun t => MvPolynomial.map_X _ _
  exact congrFun ((chartVector_map μ i y).trans (congrArg (chartVector i) hx)) j

/-- Restriction of the two literal forms to the graph of the split chart,
using the coefficient map of the specified field extension. -/
theorem row_expansion (i : Fin 6) (a : Index → K) (r : Fin 2) :
    evaluateRow i (rows a r) =
      ∑ j : Fin 14, C (a (r,j)) * MvPolynomial.map (algebraMap k K) (entries k i j) := by
  let e := MvPolynomial.renameEquiv K (Equiv.ulift : Vars.{u} ≃ Fin 5).symm
  let w := chartVector i (MvPolynomial.X (R := K))
  let φ := e.toRingHom.comp (eval₂Hom C w)
  have scalar (c : K) : φ (C c) = C c :=
    (congrArg e (eval₂Hom_C C w c)).trans (rename_C (Equiv.ulift : Vars.{u} ≃ Fin 5).symm c)
  have hx : e.toRingHom ∘ MvPolynomial.X = (fun t => MvPolynomial.X (ULift.up t)) :=
    funext fun t => rename_X (Equiv.ulift : Vars.{u} ≃ Fin 5).symm t
  have coord (j : Fin 14) : φ (MvPolynomial.X j) = entries K i j :=
    (congrArg e (eval₂Hom_X' C w j)).trans
      (congrFun ((chartVector_map e.toRingHom i MvPolynomial.X).trans
        (congrArg (chartVector i) hx)) j)
  rw [evaluateRow_graph]
  change φ (∑ j : Fin 14, C (a (r,j)) * MvPolynomial.X j) = _
  simp only [map_sum, map_mul, scalar, coord, entries_map]

theorem row_value (i : Fin 6) (a : Index → K) (x : Vars.{u} → K) (r : Fin 2) :
    eval x (evaluateRow i (rows a r)) = Chart.value (entries k i) a x r := by
  rw [row_expansion k]
  simp only [Chart.value, map_sum, map_mul, eval_C, eval_map, aeval_def]

theorem row_derivative (i : Fin 6) (a : Index → K) (x : Vars.{u} → K)
    (v : Vars.{u}) (r : Fin 2) :
    eval x (pderiv v (evaluateRow i (rows a r))) = Chart.gradient (entries k i) a x v r := by
  rw [row_expansion k]
  simp only [Chart.gradient, map_sum, pderiv_C_mul, pderiv_map, map_mul, eval_C,
    eval_map, aeval_def]

/-- Each of the six charts gives a nonzero equation controlling its Jacobian
over every extension of the original field. -/
theorem regular_chart [CharZero k] (i : Fin 6) :
    ∃ p : MvPolynomial Index k, p ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (a : Index → K),
        aeval a p ≠ 0 → Jets.Full (evaluateRow i ∘ rows a) := by
  have hpivot : entries k i (pivotIndex i) = 1 := chartVector_pivot i _
  obtain ⟨p,hp,good⟩ := Chart.avoid_critical 2 (entries k i) (pivotIndex i) hpivot
  refine ⟨p,hp,?_⟩
  intro K _ _ a hn x hx
  have zero (r : Fin 2) : Chart.value (entries k i) a x r = 0 :=
    (row_value k i a x r).symm.trans (hx r)
  obtain ⟨e,he⟩ := good K a x hn zero
  have same : (Matrix.of fun s r : Fin 2 => eval x (pderiv (e s) (evaluateRow i (rows a r)))) =
      (Chart.gradient (entries k i) a x).submatrix e id := by
    ext s r
    exact row_derivative k i a x (e s) r
  exact ⟨e, fun h => he ((congrArg Matrix.det same).symm.trans h)⟩

end
end FanoThreefolds.PanelE.GenusTen.Existence
