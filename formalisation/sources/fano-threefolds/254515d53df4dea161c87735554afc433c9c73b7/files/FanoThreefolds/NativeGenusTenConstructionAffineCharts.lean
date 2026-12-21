import FanoThreefolds.NativeGenusTenConstructionSectionCharts
import FanoThreefolds.NativeGenusSevenConstructionChartPresentation
import FanoThreefolds.APIGenusEightConstructionUnit15

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio)
open FanoThreefolds.PanelE.GenusSeven.Spinor
  (evaluateChart evaluateChart_coordinates evaluateChart_dehom fullChartCoordinates formsChartKernel)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (samePresentation samePresentation_apply)

universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] (i : Fin 6)

/-- Restrict the thirteen affine coordinates to the five graph parameters. -/
def graphMap : MvPolynomial (Fin 13) k →+* MvPolynomial (Fin 5) k :=
  evaluateChart C (pivotIndex i) (chartVector i X)

theorem graphMap_coordinates :
    (graphMap k i) ∘ fullChartCoordinates k (pivotIndex i) = chartVector i X :=
  evaluateChart_coordinates C (pivotIndex i) _ (chartVector_pivot i X)

theorem graphMap_relations (q : Fin 35) :
    graphMap k i (dehomCoeff k (pivotIndex i) (adjointQuadrics k q).val) = 0 := by
  have e := DFunLike.congr_fun (evaluateChart_dehom (C (σ := Fin 5) (R := k))
    (pivotIndex i) (chartVector i X) (chartVector_pivot i X)) (adjointQuadrics k q).val
  exact e.trans ((eval_adjointQuadrics _ _ q).trans (chartVector_valid i (X (R := k)) q))

theorem graphMap_surjective : Function.Surjective (graphMap k i) := by
  let lift : MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 13) k :=
    eval₂Hom C (chartParameters i (fullChartCoordinates k (pivotIndex i)))
  have vars : (graphMap k i) ∘ chartParameters i (fullChartCoordinates k (pivotIndex i)) =
      MvPolynomial.X (R := k) (σ := Fin 5) :=
    (chartParameters_map (graphMap k i) i _).trans ((congrArg (chartParameters i)
      (graphMap_coordinates k i)).trans (chartParameters_chartVector i X))
  have comp : (graphMap k i).comp lift = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lift, graphMap, evaluateChart]
    · intro a
      change graphMap k i (lift (X a)) = X a
      exact (congrArg (graphMap k i) (eval₂Hom_X' C _ a)).trans (congrFun vars a)
  intro f
  exact ⟨lift f, DFunLike.congr_fun comp f⟩

abbrev ChartRing :=
  Γ((adjointIdeal k).subscheme, subschemeChart (adjointIdeal k).subschemeι (pivotIndex i))

def schemeCoordinates : Fin 14 → ChartRing k i :=
  coordRatio (adjointIdeal k).subschemeι (pivotIndex i)

/-- Evaluate the parameters at functions on the actual affine chart. -/
def recoverMap : MvPolynomial (Fin 5) k →+* ChartRing k i :=
  eval₂Hom ((chartPresentation (adjointIdeal k).subschemeι (pivotIndex i)).comp C)
    (chartParameters i (schemeCoordinates k i))

theorem recoverMap_vector :
    recoverMap k i ∘ chartVector i (X (R := k)) = schemeCoordinates k i := by
  have vars : (recoverMap k i) ∘ X = chartParameters i (schemeCoordinates k i) :=
    funext (fun a => eval₂Hom_X' _ _ a)
  have pivot : schemeCoordinates k i (pivotIndex i) = 1 := by
    rw [schemeCoordinates, coordRatio, dehomCoeff_X_self, map_one]
  have h : adjointIdeal k ≤ (adjointIdeal k).subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
  have van : ∀ q, values (schemeCoordinates k i) q = 0 :=
    chart_values (adjointIdeal k).subschemeι h (pivotIndex i) (RingHom.id _)
  exact (chartVector_map (recoverMap k i) i X).trans ((congrArg (chartVector i) vars).trans
    (chartVector_recover i (schemeCoordinates k i) pivot van))

theorem recoverMap_comp_graphMap :
    (recoverMap k i).comp (graphMap k i) =
      chartPresentation (adjointIdeal k).subschemeι (pivotIndex i) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [graphMap, evaluateChart, recoverMap]
  · intro a
    let t := pivotIndex i
    let vars := chartVector i (MvPolynomial.X (R := k) (σ := Fin 5))
    have evalVar : graphMap k i (X a) = vars (t.succAbove a) :=
      eval₂Hom_X' C (vars ∘ t.succAbove) a
    have recover : recoverMap k i (vars (t.succAbove a)) =
        chartPresentation (adjointIdeal k).subschemeι t
          (dehomCoeff k t (X (t.succAbove a))) :=
      congrFun (recoverMap_vector k i) (t.succAbove a)
    exact (congrArg (recoverMap k i) evalVar).trans
      (recover.trans (congrArg (chartPresentation (adjointIdeal k).subschemeι t)
        (dehomCoeff_X_succAbove k t a)))

theorem chartKernels :
    RingHom.ker (chartPresentation (adjointIdeal k).subschemeι (pivotIndex i)) =
      RingHom.ker (graphMap k i) := by
  apply le_antisymm
  · rw [show RingHom.ker (chartPresentation (adjointIdeal k).subschemeι (pivotIndex i)) = _
      from formsChartKernel (fun _ : Fin 35 => 2) (adjointQuadrics k) (pivotIndex i)]
    apply Ideal.span_le.mpr
    rintro _ ⟨q, rfl⟩
    exact RingHom.mem_ker.mpr (graphMap_relations k i q)
  · intro a ha
    rw [← recoverMap_comp_graphMap k i]
    apply RingHom.mem_ker.mpr
    change recoverMap k i (graphMap k i a) = 0
    rw [RingHom.mem_ker.mp ha, map_zero]

/-- The actual structure ring on each of the six mixed pivots is polynomial. -/
def chartRingEquiv : ChartRing k i ≃+* MvPolynomial (Fin 5) k :=
  samePresentation (chartPresentation (adjointIdeal k).subschemeι (pivotIndex i)) (graphMap k i)
    (chartPresentation_surjective _ _) (graphMap_surjective k i) (chartKernels k i)

theorem chartRingEquiv_presentation (a : MvPolynomial (Fin 13) k) :
    chartRingEquiv k i (chartPresentation (adjointIdeal k).subschemeι (pivotIndex i) a) =
      graphMap k i a :=
  samePresentation_apply _ _ _ _ _ _

theorem chartRingEquiv_coordinate (a : Fin 14) :
    chartRingEquiv k i (schemeCoordinates k i a) = chartVector i (X (R := k)) a :=
  (chartRingEquiv_presentation k i (fullChartCoordinates k (pivotIndex i) a)).trans
    (congrFun (graphMap_coordinates k i) a)

theorem chartRingEquiv_scalar (c : k) :
    chartRingEquiv k i (chartPresentation (adjointIdeal k).subschemeι (pivotIndex i) (C c)) =
      C c := by
  rw [chartRingEquiv_presentation]
  simp [graphMap, evaluateChart]

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
