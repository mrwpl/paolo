import FanoThreefolds.NativeGenusTenConstructionSmoothFlag
import FanoThreefolds.NativeGenusSevenConstructionAffineGenericPoint
import FanoThreefolds.PanelBRestartConstructionBoundaryCharts
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas (overlap_eq_basicOpen)
open FanoThreefolds.PanelE.GenusSeven.Spinor (affine_point_of_nonzero_sections)
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

abbrev ambient := (adjointIdeal k).subscheme
abbrev embedding := (adjointIdeal k).subschemeι
abbrev ambientBase := embedding k ≫ projToSpecCoeff k 13

theorem ambient_smooth_dimension [IsAlgClosed k] :
    SmoothOfRelativeDimension 5 (ambientBase k) := by
  let L : Fin 0 → Lin k := Fin.elim0
  have ideal : (embedding k).ker = cut L := by
    change (adjointIdeal k).subschemeι.ker = cut L
    rw [Scheme.IdealSheafData.ker_subschemeι]
    simp only [cut, iSup_of_empty, sup_bot_eq]
  have regular : regularRows L := by
    intro i x _
    have minor (M : Matrix (Fin 0) (Fin 0) k) : M.det ≠ 0 :=
      fun hz => one_ne_zero ((Matrix.det_fin_zero (A := M)).symm.trans hz)
    exact ⟨Function.Embedding.ofIsEmpty, minor _⟩
  exact smooth_of_regularRows L (embedding k) ideal regular

theorem open_domain (i : Fin 6) : IsDomain (ChartRing k i) :=
  (chartRingEquiv k i).toMulEquiv.isDomain (MvPolynomial (Fin 5) k)

theorem open_integral (i : Fin 6) :
    IsIntegral (subschemeChart (embedding k) (pivotIndex i)).toScheme := by
  letI := open_domain k i
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (embedding k) (pivotIndex i)).isoSpec.inv

/-- At e = f = i = j = h = 1 the six pivot coordinates are
1, 1, -1, -1, 1, 1. This calculation works in every characteristic. -/
private theorem all_pivots (i : Fin 6) :
    chartVector 0 (fun _ => (1 : k)) (pivotIndex i) ≠ 0 := by
  let v : Fin 5 → k := fun _ => 1
  fin_cases i
  · change graph v 0 ≠ 0
    simp [graph, v]
  · change graph v 1 ≠ 0
    simp [graph, v]
  · change graph v 2 ≠ 0
    simp [graph, v, sub_eq_add_neg, add_assoc]
  · change graph v 3 ≠ 0
    simp [graph, v, sub_eq_add_neg, add_assoc]
  · change graph v 4 ≠ 0
    simp [graph, v]
  · change graph v 5 ≠ 0
    simp [graph, v]

theorem pivot_coordinate_ne_zero (i : Fin 6) :
    schemeCoordinates k 0 (pivotIndex i) ≠ 0 := by
  intro hz
  have poly : chartVector 0 (X (R := k)) (pivotIndex i) = 0 :=
    (chartRingEquiv_coordinate k 0 (pivotIndex i)).symm.trans
      ((congrArg (chartRingEquiv k 0) hz).trans (map_zero _))
  let φ := eval₂Hom (RingHom.id k) (fun _ : Fin 5 => (1 : k))
  have vars : φ ∘ X = (fun _ : Fin 5 => (1 : k)) := funext fun a => eval₂Hom_X' _ _ a
  have ev := (chartVector_map φ 0 X).trans (congrArg (chartVector 0) vars)
  exact all_pivots k i ((congrFun ev (pivotIndex i)).symm.trans
    ((congrArg φ poly).trans (map_zero φ)))

theorem common_point :
    ∃ x : ambient k, ∀ i : Fin 6, x ∈ subschemeChart (embedding k) (pivotIndex i) := by
  let U : (ambient k).Opens := subschemeChart (embedding k) 0
  obtain ⟨x, hx⟩ := affine_point_of_nonzero_sections (X := ambient k) (U := U)
    (isAffineOpen_subschemeChart (embedding k) 0) (open_domain k 0)
  refine ⟨x, fun i => ?_⟩
  have hit : x ∈ U ⊓ subschemeChart (embedding k) (pivotIndex i) := by
    rw [show U = subschemeChart (embedding k) 0 from rfl,
      overlap_eq_basicOpen (embedding k) 0 (pivotIndex i)]
    exact hx _ (pivot_coordinate_ne_zero k i)
  exact hit.2

theorem ambient_integral : IsIntegral (ambient k) := by
  obtain ⟨x, hx⟩ := common_point k
  have ker : adjointIdeal k ≤ (embedding k).ker :=
    (Scheme.IdealSheafData.ker_subschemeι (adjointIdeal k)).symm.le
  exact PanelB.Plucker.integral_of_common_charts
    (fun i : Fin 6 => subschemeChart (embedding k) (pivotIndex i))
    (pivot_cover (embedding k) ker) (open_integral k) x hx

theorem ambient_dimension [IsAlgClosed k] : topologicalKrullDim (ambient k) = (5 : ℕ) := by
  letI := ambient_smooth_dimension k
  letI : Nonempty (ambient k) := ⟨(common_point k).choose⟩
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 5 (ambientBase k)

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
