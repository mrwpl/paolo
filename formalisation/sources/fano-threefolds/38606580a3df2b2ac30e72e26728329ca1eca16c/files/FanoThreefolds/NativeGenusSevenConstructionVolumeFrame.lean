import FanoThreefolds.NativeGenusSevenConstructionVolumeJacobian
import FanoThreefolds.NativeGenusSevenConstructionAmbient
import FanoThreefolds.PanelEPointProjAtlasTransitions

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_generates topForm_restrict)
open FanoThreefolds.PanelB (resRing)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Adjacent
open Spinor
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

abbrev j0 (b : Bool) : Fin 16 := if b then 1 else 0
abbrev U (b : Bool) := subschemeChart (embedding k) (j0 b)
abbrev W := intersectChart (embedding k) 0 1
abbrev left := leftRes (embedding k) 0 1
abbrev right := rightRes (embedding k) 0 1
abbrev inversePivot := right k (coordRatio (embedding k) 1 0)
abbrev omega := Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (ambientBase k)) 10
def raw (j : Fin 16) (i : Fin 10) : Γ(ambient k,subschemeChart (embedding k) j) := (Spinor.chartRingEquiv k j).symm (X i)
def coords (b : Bool) : Fin 10 → Γ(ambient k,U k b) := if b then orient (raw k (j0 b)) else raw k (j0 b)
abbrev frameSection (b : Bool) := topForm (ambientBase k) (coords k b)
def constants (V : (ambient k).Opens) : k →+* Γ(ambient k,V) :=
  ((ambientBase k).appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

theorem constants_res {A B : (ambient k).Opens} (h : B ≤ A) (t : k) :
    resRing h (constants k A t) = constants k B t :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((ambientBase k).appLE_map (le_top : A ≤ _)
    (homOfLE h).op)) _

private theorem inverse_C (j : Fin 16) (c : k) :
    (Spinor.chartRingEquiv k j).symm (C c) = constants k (subschemeChart (embedding k) j) c :=
  ((Spinor.chartRingEquiv k j).symm_apply_eq.mpr (chartRingEquiv_scalar k j c).symm).trans
    (chartPresentation_C (embedding k) j c)

theorem chart_unit (b : Bool) (r : Γ(ambient k,U k b)) (hr : IsUnit r) :
    ∃ a : kˣ, constants k (U k b) a.val = r := by
  let e := Spinor.chartRingEquiv k (j0 b)
  obtain ⟨a,ha,h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (hr.map e.toMonoidHom)
  refine ⟨ha.unit,?_⟩
  rw [ha.unit_spec,← inverse_C]
  exact e.symm_apply_eq.mpr h.symm

private def cellAlgebra (b : Bool) :
    letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
    MvPolynomial (Fin 10) Γ(Spec (.of k),⊤) ≃ₐ[Γ(Spec (.of k),⊤)] Γ(ambient k,U k b) := by
  letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
  let c := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  refine AlgEquiv.ofRingEquiv (f := (MvPolynomial.mapEquiv (Fin 10) c).trans (Spinor.chartRingEquiv k (j0 b)).symm) ?_
  intro a
  change (Spinor.chartRingEquiv k (j0 b)).symm (MvPolynomial.map c.toRingHom (C a)) = _
  rw [map_C,inverse_C]
  change ((ambientBase k).appLE ⊤ _ le_top).hom (c.symm (c a)) = _
  rw [c.symm_apply_apply]
  rfl

private theorem cellAlgebra_X (b : Bool) (i : Fin 10) :
    letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
    cellAlgebra k b (X i) = raw k (j0 b) i := by
  letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
  change (Spinor.chartRingEquiv k (j0 b)).symm (MvPolynomial.map _ (X i)) = _
  rw [map_X]
  rfl

theorem frame_basis (b : Bool) :
    Function.Bijective (fun r : Γ(ambient k,U k b) => r • frameSection k b) := by
  letI := ((ambientBase k).appLE ⊤ (U k b) le_top).hom.toAlgebra
  let c := cellAlgebra k b
  let o := if b then orientation Γ(Spec (.of k),⊤) else
    (AlgEquiv.refl : MvPolynomial (Fin 10) Γ(Spec (.of k),⊤) ≃ₐ[Γ(Spec (.of k),⊤)]
      MvPolynomial (Fin 10) Γ(Spec (.of k),⊤))
  let e := o.trans c
  have hx : (fun i : Fin 10 => e (X i)) = coords k b := by
    cases b
    · exact funext (cellAlgebra_X k false)
    · change (fun i : Fin 10 => c (orientation _ (X i))) = orient (raw k 1)
      simp only [orientation_X]
      exact (orient_map c.toRingHom X).trans (congrArg orient (funext (cellAlgebra_X k true)))
  have h := topForm_generates (ambientBase k) (U := U k b) (isAffineOpen_subschemeChart _ _)
    (isAffineOpen_top (Spec (.of k))) le_top e.symm
  exact (congrArg (fun xs : Fin 10 → Γ(ambient k,U k b) =>
    Function.Bijective (fun r : Γ(ambient k,U k b) => r • topForm (ambientBase k) xs)) hx).mp h

theorem ratios_graph (j : Fin 16) : coordRatio (embedding k) j = chartVector j (raw k j) := by
  funext i
  exact ((Spinor.chartRingEquiv k j).eq_symm_apply.mpr (chartRingEquiv_coordinate k j i)).trans
    (congrFun (chartVector_map (Spinor.chartRingEquiv k j).symm.toRingHom j (X (R := k))) i)

private theorem left_values :
    (left k) ∘ coordRatio (embedding k) 0 = graphVector ((left k) ∘ raw k 0) :=
  (congrArg ((left k) ∘ ·) (ratios_graph k 0)).trans (chartVector_map (left k) 0 (raw k 0))

private theorem right_values :
    (right k) ∘ coordRatio (embedding k) 1 = chartVector 1 ((right k) ∘ raw k 1) :=
  (congrArg ((right k) ∘ ·) (ratios_graph k 1)).trans (chartVector_map (right k) 1 (raw k 1))

private theorem left_value (i : Fin 16) :
    left k (coordRatio (embedding k) 0 i) = graphVector ((left k) ∘ raw k 0) i :=
  congrFun (left_values k) i

private theorem reciprocal_on_overlap :
    inversePivot k * left k (coordRatio (embedding k) 0 1) = 1 :=
  (ratio_transition (embedding k) 0 1 0).trans (left_value k 0)

theorem inverse_rule : inversePivot k * left k (raw k 0 0) = 1 := by
  have pivot : left k (coordRatio (embedding k) 0 1) = left k (raw k 0 0) :=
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
  have scaled : q = fun i => inversePivot k * graphVector x i := by
    funext i
    let u := left k (coordRatio (embedding k) 0 1)
    have step : q i * u = graphVector x i :=
      (ratio_transition (embedding k) 0 1 i).trans (left_value k i)
    exact scale_by_reciprocal (q i) u (inversePivot k) (graphVector x i)
      (reciprocal_on_overlap k) step
  have params : (right k) ∘ raw k 1 = parameters 1 q :=
    (parameters_chartVector 1 _).symm.trans (congrArg (parameters 1) (right_values k).symm)
  change (right k) ∘ orient (raw k 1) = exchange x (inversePivot k)
  exact (orient_map _ _).trans ((congrArg orient params).trans
    ((congrArg (fun w => orient (parameters 1 w)) scaled).trans (orient_scaled_graph x _ (inverse_rule k))))

theorem volume_transition :
    (omega k).val.map (homOfLE (show W k ≤ U k true from inf_le_right)).op (frameSection k true) =
      (inversePivot k)^8 • (show Γ(omega k,W k) from (omega k).val.map
        (homOfLE (show W k ≤ U k false from inf_le_left)).op (frameSection k false)) := by
  have aff : IsAffineOpen (W k) := by
    change IsAffineOpen (embedding k ⁻¹ᵁ (Proj.basicOpen (polyGrading k 15) (X (0 : Fin 16)) ⊓
      Proj.basicOpen (polyGrading k 15) (X 1)))
    rw [← Proj.basicOpen_mul]
    apply IsAffineOpen.preimage
    exact Proj.isAffineOpen_basicOpen (polyGrading k 15) _ (SetLike.mul_mem_graded
      (X_mem_degree_one k (0 : Fin 16)) (X_mem_degree_one k (1 : Fin 16))) (by decide : 0 < 1+1)
  have r := topForm_restrict (ambientBase k) (show W k ≤ U k true from inf_le_right) (coords k true)
  have l := topForm_restrict (ambientBase k) (show W k ≤ U k false from inf_le_left) (coords k false)
  exact r.trans ((congrArg (topForm (ambientBase k) (U := W k)) (coord_change k)).trans
    ((volume (ambientBase k) aff _ _ (inverse_rule k)).trans (congrArg ((inversePivot k)^8 • ·) l.symm)))

end
end FanoThreefolds.PanelE.GenusSeven.Adjacent
