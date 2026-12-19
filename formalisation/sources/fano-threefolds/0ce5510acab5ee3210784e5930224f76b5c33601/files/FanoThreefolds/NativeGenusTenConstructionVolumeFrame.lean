import FanoThreefolds.NativeGenusTenConstructionVolumeJacobian
import FanoThreefolds.NativeGenusTenConstructionAmbient
import FanoThreefolds.PanelEPointProjAtlasTransitions

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_generates topForm_restrict)
open FanoThreefolds.PanelB (resRing)
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjacent
open FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

abbrev pivot (b : Bool) : Fin 6 := if b then 1 else 0
abbrev j0 (b : Bool) : Fin 14 := pivotIndex (pivot b)
abbrev U (b : Bool) := subschemeChart (embedding k) (j0 b)
abbrev W := intersectChart (embedding k) 0 1
abbrev left := leftRes (embedding k) 0 1
abbrev right := rightRes (embedding k) 0 1
abbrev inversePivot := right k (coordRatio (embedding k) 1 0)
abbrev omega := Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (ambientBase k)) 5
def raw (j : Fin 6) (i : Fin 5) : Γ(ambient k,subschemeChart (embedding k) (pivotIndex j)) :=
  (Adjoint.chartRingEquiv k j).symm (MvPolynomial.X i)
def coords (b : Bool) : Fin 5 → Γ(ambient k,U k b) := orient b (raw k (pivot b))
abbrev frameSection (b : Bool) := topForm (ambientBase k) (coords k b)
def constants (V : (ambient k).Opens) : k →+* Γ(ambient k,V) :=
  ((ambientBase k).appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

theorem constants_res {A B : (ambient k).Opens} (h : B ≤ A) (t : k) :
    resRing h (constants k A t) = constants k B t :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((ambientBase k).appLE_map (le_top : A ≤ _)
    (homOfLE h).op)) _

private theorem inverse_C (j : Fin 6) (c : k) :
    (Adjoint.chartRingEquiv k j).symm (MvPolynomial.C c) =
      constants k (subschemeChart (embedding k) (pivotIndex j)) c :=
  ((Adjoint.chartRingEquiv k j).symm_apply_eq.mpr (Adjoint.chartRingEquiv_scalar k j c).symm).trans
    (chartPresentation_C (embedding k) (pivotIndex j) c)

theorem chart_unit (b : Bool) (r : Γ(ambient k,U k b)) (hr : IsUnit r) :
    ∃ a : kˣ, constants k (U k b) a.val = r := by
  let e : Γ(ambient k,U k b) ≃+* MvPolynomial (Fin 5) k := Adjoint.chartRingEquiv k (pivot b)
  have imageUnit : IsUnit (e r) := hr.map e.toMonoidHom
  obtain ⟨a,ha,h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp imageUnit
  refine ⟨ha.unit,?_⟩
  rw [ha.unit_spec, ← inverse_C k (pivot b)]
  exact e.symm_apply_eq.mpr h.symm

private def cellAlgebra (b : Bool) :
    letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
    MvPolynomial (Fin 5) Γ(Spec (.of k),⊤) ≃ₐ[Γ(Spec (.of k),⊤)] Γ(ambient k,U k b) := by
  letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
  let c := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  refine AlgEquiv.ofRingEquiv (f := (MvPolynomial.mapEquiv (Fin 5) c).trans
    (Adjoint.chartRingEquiv k (pivot b)).symm) ?_
  intro a
  change (Adjoint.chartRingEquiv k (pivot b)).symm
    (MvPolynomial.map c.toRingHom (MvPolynomial.C a)) = _
  rw [MvPolynomial.map_C, inverse_C]
  change ((ambientBase k).appLE ⊤ (U k b) le_top).hom (c.symm (c a)) = _
  rw [c.symm_apply_apply]
  rfl

private theorem cellAlgebra_X (b : Bool) (i : Fin 5) :
    letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
    cellAlgebra k b (X i) = raw k (pivot b) i := by
  letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
  let c := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  change (Adjoint.chartRingEquiv k (pivot b)).symm
    (MvPolynomial.map c.toRingHom (MvPolynomial.X i)) = _
  rw [MvPolynomial.map_X]
  rfl

theorem frame_basis (b : Bool) :
    Function.Bijective (fun r : Γ(ambient k,U k b) => r • frameSection k b) := by
  letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
  let c := cellAlgebra k b
  let o := orientation Γ(Spec (.of k),⊤) b
  let e := o.trans c
  have hx : (fun i : Fin 5 => e (X i)) = coords k b := by
    change (fun i : Fin 5 => c (orientation _ b (X i))) = orient b (raw k (pivot b))
    simp only [orientation_X]
    exact (orient_map c.toRingHom b X).trans
      (congrArg (orient b) (funext (cellAlgebra_X k b)))
  have h := topForm_generates (ambientBase k) (U := U k b) (isAffineOpen_subschemeChart _ _)
    (isAffineOpen_top (Spec (.of k))) le_top e.symm
  exact (congrArg (fun xs : Fin 5 → Γ(ambient k,U k b) =>
    Function.Bijective (fun r : Γ(ambient k,U k b) => r • topForm (ambientBase k) xs)) hx).mp h

theorem ratios_graph (j : Fin 6) : coordRatio (embedding k) (pivotIndex j) = chartVector j (raw k j) := by
  funext i
  let e : Adjoint.ChartRing k j ≃+* MvPolynomial (Fin 5) k := Adjoint.chartRingEquiv k j
  have h : e (schemeCoordinates k j i) = chartVector j (MvPolynomial.X (R := k)) i :=
    Adjoint.chartRingEquiv_coordinate k j i
  exact (e.eq_symm_apply.mpr h).trans
    (congrFun (chartVector_map e.symm.toRingHom j (MvPolynomial.X (R := k))) i)

private theorem left_values :
    (left k) ∘ coordRatio (embedding k) 0 = graph ((left k) ∘ raw k 0) :=
  (congrArg ((left k) ∘ ·) (ratios_graph k 0)).trans (chartVector_map (left k) 0 (raw k 0))

private theorem right_values :
    (right k) ∘ coordRatio (embedding k) 1 = chartVector 1 ((right k) ∘ raw k 1) :=
  (congrArg ((right k) ∘ ·) (ratios_graph k 1)).trans (chartVector_map (right k) 1 (raw k 1))

private theorem left_value (i : Fin 14) :
    left k (coordRatio (embedding k) 0 i) = graph ((left k) ∘ raw k 0) i :=
  congrFun (left_values k) i

private theorem reciprocal_on_overlap :
    inversePivot k * left k (coordRatio (embedding k) 0 1) = 1 :=
  (ratio_transition (embedding k) 0 1 0).trans (left_value k 0)

theorem inverse_rule : inversePivot k * left k (raw k 0 3) = 1 := by
  have pivot : left k (coordRatio (embedding k) 0 1) = left k (raw k 0 3) :=
    left_value k 1
  exact (congrArg (fun t : Γ(ambient k,W k) => inversePivot k * t) pivot.symm).trans
    (reciprocal_on_overlap k)

private theorem scale_by_reciprocal {R : Type*} [CommRing R] (a u z v : R)
    (hz : z * u = 1) (ha : a * u = v) : a = z * v :=
  calc
    a = a * 1 := (mul_one _).symm
    _ = a * (z * u) := congrArg (a * ·) hz.symm
    _ = z * (a * u) := mul_left_comm _ _ _
    _ = z * v := congrArg (z * ·) ha

theorem coord_change : (right k) ∘ coords k true =
    exchange ((left k) ∘ coords k false) (inversePivot k) := by
  let x := (left k) ∘ raw k 0
  let q := (right k) ∘ coordRatio (embedding k) 1
  have scaled : q = fun i => inversePivot k * graph x i := by
    funext i
    let u := left k (coordRatio (embedding k) 0 1)
    have step : q i * u = graph x i :=
      (ratio_transition (embedding k) 0 1 i).trans (left_value k i)
    exact scale_by_reciprocal (q i) u (inversePivot k) (graph x i)
      (reciprocal_on_overlap k) step
  have params : (right k) ∘ raw k 1 = chartParameters 1 q :=
    (chartParameters_chartVector 1 _).symm.trans (congrArg (chartParameters 1) (right_values k).symm)
  change (right k) ∘ orient true (raw k 1) =
    exchange ((left k) ∘ orient false (raw k 0)) (inversePivot k)
  rw [orient_map, orient_map, params, scaled]
  exact orient_scaled_graph x (inversePivot k) (inverse_rule k)

theorem volume_transition :
    (omega k).val.map (homOfLE (show W k ≤ U k true from inf_le_right)).op (frameSection k true) =
      (inversePivot k)^3 • (show Γ(omega k,W k) from (omega k).val.map
        (homOfLE (show W k ≤ U k false from inf_le_left)).op (frameSection k false)) := by
  have aff : IsAffineOpen (W k) := by
    change IsAffineOpen (embedding k ⁻¹ᵁ (Proj.basicOpen (polyGrading k 13) (X (0 : Fin 14)) ⊓
      Proj.basicOpen (polyGrading k 13) (X 1)))
    rw [← Proj.basicOpen_mul]
    apply IsAffineOpen.preimage
    exact Proj.isAffineOpen_basicOpen (polyGrading k 13) _ (SetLike.mul_mem_graded
      (X_mem_degree_one k (0 : Fin 14)) (X_mem_degree_one k (1 : Fin 14))) (by decide : 0 < 1+1)
  have r := topForm_restrict (ambientBase k) (show W k ≤ U k true from inf_le_right) (coords k true)
  have l := topForm_restrict (ambientBase k) (show W k ≤ U k false from inf_le_left) (coords k false)
  exact r.trans ((congrArg (topForm (ambientBase k) (U := W k)) (coord_change k)).trans
    ((volume (ambientBase k) aff ((left k) ∘ coords k false) (inversePivot k) (inverse_rule k)).trans
      (congrArg ((inversePivot k)^3 • ·) l.symm)))

end
end FanoThreefolds.PanelE.GenusTen.Adjacent
