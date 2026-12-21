import FanoThreefolds.NativeGenusTenConstructionSectionCharts
import FanoThreefolds.NativeGenusSevenConstructionChartPresentation
import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.LowGenusFormRestriction

/-! No ambient hyperplane contains the adjoint variety. We use the literal
Plücker graph and choose test points only over the original field. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (variableBasis variableBasis_apply variableForm)
open FanoThreefolds.PanelG.RegularCut (equationIdeal)

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition.Slice
open GenusSeven.Spinor (evaluateChart evaluateChart_dehom formsChartKernel)
open GenusTen (adjointIdeal adjointQuadrics)
open GenusTen.Adjoint (graph chart_form_zero graph_pivot graph_vanishes eval_adjointQuadrics)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
variable {k : Type u} [Field k]

private theorem graph_zero (F : polyGrading k 13 1) (h : equationIdeal F ≤ adjointIdeal k)
    (t : Fin 5 → k) : eval₂Hom (RingHom.id k) (graph t) F.val = 0 := by
  let p : Fin 14 := 0
  let e := evaluateChart (RingHom.id k) p (graph t)
  have ev (x : MvPolynomial (Fin 14) k) :
      e (dehomCoeff k p x) = eval₂Hom (RingHom.id k) (graph t) x :=
    DFunLike.congr_fun (evaluateChart_dehom (RingHom.id k) p (graph t) (graph_pivot t)) x
  have rel : RingHom.ker (chartPresentation (adjointIdeal k).subschemeι p) ≤ RingHom.ker e := by
    rw [show RingHom.ker (chartPresentation (adjointIdeal k).subschemeι p) = _
      from formsChartKernel (fun _ : Fin 35 => 2) (adjointQuadrics k) p]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr ((ev _).trans
      ((eval_adjointQuadrics (RingHom.id k) _ i).trans (graph_vanishes t i)))
  rw [← ev]
  exact RingHom.mem_ker.mp (rel (RingHom.mem_ker.mpr (chart_form_zero (adjointIdeal k).subschemeι F
    (h.trans_eq (Scheme.IdealSheafData.ker_subschemeι (adjointIdeal k)).symm) p)))

variable [CharZero k]

private theorem cubic_trace {a b c : k} (h : ∀ t : k, a*t + b*t^2 + c*t^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have p : 6*a = 0 := by linear_combination 6 * h 1 - 2 * h (-1) - h 2
  have q : 2*b = 0 := by linear_combination h 1 + h (-1)
  have r : 6*c = 0 := by linear_combination h 2 - 3 * h 1 - h (-1)
  exact ⟨(mul_eq_zero.mp p).resolve_left (by norm_num),
    (mul_eq_zero.mp q).resolve_left (by norm_num),(mul_eq_zero.mp r).resolve_left (by norm_num)⟩

set_option maxHeartbeats 520000 in
private theorem graph_read (a : Fin 14 → k)
    (all : ∀ t, ∑ i, a i * graph t i = 0) (e f i j h : k) :
    let A := -h - e*j + f*i
    let B := i^2 - f*j
    let C := f^2 - i*e
    a 0 + a 1*j + a 2*(h*A-B*C) + a 3*(A*j-B*i) + a 4*(e*h-f*C) + a 5*e +
      a 6*(f*A-B*e) + a 7*f + a 8*B + a 9*(-i) + a 10*(C*j-h*i) + a 11*C +
      a 12*h + a 13*A = 0 := by
  intro A B C
  simpa [graph,Fin.sum_univ_succ,A,B,C,add_assoc] using all ![e,f,i,j,h]

set_option maxHeartbeats 750000 in
private theorem graph_total (a : Fin 14 → k)
    (all : ∀ t, ∑ i, a i * graph t i = 0) : a = 0 := by
  have read := graph_read a all
  have z0 : a 0 = 0 := by simpa using read 0 0 0 0 0
  have z1 : a 1 = 0 := by simpa [z0] using read 0 0 0 1 0
  have z5 : a 5 = 0 := by simpa [z0] using read 1 0 0 0 0
  have col : ∀ t, a 7*t + a 11*t^2 + (-a 4)*t^3 = 0 := by
    intro t
    have h := read 0 t 0 0 0
    simp [z0] at h
    linear_combination h
  have row : ∀ t, (-a 9)*t + a 8*t^2 + (-a 3)*t^3 = 0 := by
    intro t
    have h := read 0 0 t 0 0
    simp [z0] at h
    linear_combination h
  have diag : ∀ t, (a 12-a 13)*t + (-a 2)*t^2 + 0*t^3 = 0 := by
    intro t
    have h := read 0 0 0 0 t
    simp [z0] at h
    linear_combination h
  obtain ⟨z7,z11,neg4⟩ := cubic_trace col
  obtain ⟨neg9,z8,neg3⟩ := cubic_trace row
  obtain ⟨eq,neg2,_⟩ := cubic_trace diag
  have z4 := neg_eq_zero.mp neg4
  have z9 := neg_eq_zero.mp neg9
  have z3 := neg_eq_zero.mp neg3
  have z2 := neg_eq_zero.mp neg2
  have z13 : a 13 = 0 := by simpa [z0,z1,z3,z5] using read 1 0 0 1 0
  have z12 := (sub_eq_zero.mp eq).trans z13
  have z6 : a 6 = 0 := by
    simpa [z0,z2,z4,z7,z11,z12,z13] using read 0 1 0 0 1
  have z10 : a 10 = 0 := by
    simpa [z0,z2,z3,z8,z9,z12,z13] using read 0 0 1 0 1
  funext i
  change a i = 0
  fin_cases i <;> assumption

theorem linear_zero_of_below (F : polyGrading k 13 1) (h : equationIdeal F ≤ adjointIdeal k) :
    F = 0 := by
  have mem : F ∈ Submodule.span k (Set.range (variableBasis k 13)) := by
    rw [(variableBasis k 13).span_eq]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp mem
  have exp : ∑ i, C (a i) * MvPolynomial.X i = F.val := by
    rw [← ha]
    simp only [Submodule.coe_sum,Submodule.coe_smul,variableBasis_apply,variableForm,smul_eq_C_mul]
  have van : ∀ t, ∑ i, a i * graph t i = 0 := by
    intro t
    have v := graph_zero F h t
    rw [← exp,map_sum] at v
    simpa only [map_mul,eval₂Hom_C,eval₂Hom_X',RingHom.id_apply] using v
  have z := graph_total a van
  rw [← ha,z]
  simp

end FanoThreefolds.PanelE.GenusTenRecognition.Slice
