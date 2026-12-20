import FanoThreefolds.NativeGenusSevenConstructionChartPresentation
import FanoThreefolds.APIGenusEightConstructionUnit15

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def parameters (j : Fin 16) (z : Fin 16 → R) : Fin 10 → R := alternatingPart (frame j z)

theorem parameters_map (κ : R →+* S) (j : Fin 16) (z : Fin 16 → R) :
    κ ∘ parameters j z = parameters j (κ ∘ z) := by
  have p (b : Fin 16 → R) : κ ∘ alternatingPart b = alternatingPart (κ ∘ b) := by
    funext i
    fin_cases i <;> rfl
  exact (p (frame j z)).trans (congrArg alternatingPart (frame_map κ j z))

theorem graphVector_map (κ : R →+* S) (a : Fin 10 → R) :
    κ ∘ graphVector a = graphVector (κ ∘ a) := by
  funext i
  fin_cases i <;> simp [graphVector, vector, PanelB.Plucker.signedFive, PanelB.Plucker.five]

theorem chartVector_map (κ : R →+* S) (j : Fin 16) (a : Fin 10 → R) :
    κ ∘ chartVector j a = chartVector j (κ ∘ a) :=
  (frame_symm_map κ j (graphVector a)).trans (congrArg (frame j).symm (graphVector_map κ a))

theorem parameters_chartVector (j : Fin 16) (a : Fin 10 → R) :
    parameters j (chartVector j a) = a := by
  unfold parameters chartVector
  rw [Equiv.apply_symm_apply]
  exact alternatingPart_vector _ _ _

variable (k : Type u) [Field k] (j : Fin 16)

theorem graphMap_surjective : Function.Surjective (graphMap k j) := by
  let lift : MvPolynomial (Fin 10) k →+* MvPolynomial (Fin 15) k :=
    eval₂Hom C (parameters j (fullChartCoordinates k j))
  have onVars : (graphMap k j) ∘ parameters j (fullChartCoordinates k j) =
      MvPolynomial.X (R := k) (σ := Fin 10) :=
    (parameters_map (graphMap k j) j _).trans ((congrArg (parameters j)
      (graphMap_coordinates k j)).trans (parameters_chartVector j X))
  have comp : (graphMap k j).comp lift = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lift, graphMap, evaluateChart]
    · intro i
      change graphMap k j (lift (X i)) = X i
      exact (congrArg (graphMap k j) (eval₂Hom_X' C _ i)).trans (congrFun onVars i)
  intro f
  exact ⟨lift f, DFunLike.congr_fun comp f⟩

def recoverMap : MvPolynomial (Fin 10) k →+* ChartRing k j :=
  eval₂Hom ((chartPresentation (spinorIdeal k).subschemeι j).comp C)
    (parameters j (schemeCoordinates k j))

theorem recoverMap_vector :
    recoverMap k j ∘ chartVector j (X (R := k)) = schemeCoordinates k j := by
  have vars : (recoverMap k j) ∘ X = parameters j (schemeCoordinates k j) :=
    funext (fun a => eval₂Hom_X' _ _ a)
  exact (chartVector_map (recoverMap k j) j X).trans ((congrArg (chartVector j) vars).trans
    (chartVector_recover j (schemeCoordinates k j) (schemeCoordinates_pivot k j)
      (schemeCoordinates_valid k j)))

theorem recoverMap_comp_graphMap :
    (recoverMap k j).comp (graphMap k j) = chartPresentation (spinorIdeal k).subschemeι j := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [graphMap, evaluateChart, recoverMap]
  · intro a
    let vars := chartVector j (MvPolynomial.X (R := k) (σ := Fin 10))
    have evalVar : graphMap k j (MvPolynomial.X a) = vars (j.succAbove a) :=
      eval₂Hom_X' C (vars ∘ j.succAbove) a
    have recover : recoverMap k j (vars (j.succAbove a)) =
        chartPresentation (spinorIdeal k).subschemeι j
          (dehomCoeff k j (MvPolynomial.X (j.succAbove a))) :=
      congrFun (recoverMap_vector k j) (j.succAbove a)
    exact (congrArg (recoverMap k j) evalVar).trans
      (recover.trans (congrArg (chartPresentation (spinorIdeal k).subschemeι j)
        (dehomCoeff_X_succAbove k j a)))

theorem chartKernels :
    RingHom.ker (chartPresentation (spinorIdeal k).subschemeι j) = RingHom.ker (graphMap k j) := by
  apply le_antisymm
  · rw [show RingHom.ker (chartPresentation (spinorIdeal k).subschemeι j) = _ from
        formsChartKernel (fun _ : Fin 10 => 2) (cartanQuadrics k) j]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (graphMap_relations k j i)
  · intro a ha
    rw [← recoverMap_comp_graphMap k j]
    apply RingHom.mem_ker.mpr
    change recoverMap k j (graphMap k j a) = 0
    rw [RingHom.mem_ker.mp ha, map_zero]

/-- Every actual distinguished open in the ten-Cartan-quadric subscheme has the
ten freely independent coefficients of an alternating matrix as its affine ring. -/
def chartRingEquiv : ChartRing k j ≃+* MvPolynomial (Fin 10) k :=
  FanoThreefolds.PanelE.API20261208.GenusEight.Frame.samePresentation
    (chartPresentation (spinorIdeal k).subschemeι j) (graphMap k j)
    (chartPresentation_surjective _ _) (graphMap_surjective k j) (chartKernels k j)

theorem chartRingEquiv_presentation (a : MvPolynomial (Fin 15) k) :
    chartRingEquiv k j (chartPresentation (spinorIdeal k).subschemeι j a) = graphMap k j a :=
  FanoThreefolds.PanelE.API20261208.GenusEight.Frame.samePresentation_apply _ _ _ _ _ _

theorem chartRingEquiv_coordinate (i : Fin 16) :
    chartRingEquiv k j (schemeCoordinates k j i) = chartVector j (X (R := k)) i :=
  (chartRingEquiv_presentation k j (fullChartCoordinates k j i)).trans
    (congrFun (graphMap_coordinates k j) i)

theorem chartRingEquiv_scalar (c : k) :
    chartRingEquiv k j (chartPresentation (spinorIdeal k).subschemeι j (C c)) = C c := by
  rw [chartRingEquiv_presentation]
  simp [graphMap, evaluateChart]

end
end FanoThreefolds.PanelE.GenusSeven.Spinor
