import FanoThreefolds.NativeGenusNineConstructionAdjacentCoordinates

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_generates topForm_restrict)
open FanoThreefolds.PanelB (resRing)

universe u
namespace FanoThreefolds.PanelE.GenusNine.Adjacent
open Transversal
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]
noncomputable abbrev base := embedding k ≫ projToSpecCoeff k 13
noncomputable abbrev omega := Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (base k)) 6
noncomputable abbrev frame (m : Fin 3 → Bool) := topForm (base k) (localCoordinates k m)
noncomputable def constants (U : (lagrangianIdeal k).subscheme.Opens) :=
  ((base k).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

theorem constants_res {U V : (lagrangianIdeal k).subscheme.Opens} (h : V ≤ U) (a : k) :
    resRing h (constants k U a) = constants k V a :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((base k).appLE_map (le_top : U ≤ _) (homOfLE h).op)) _

theorem cellRing_C (m : Fin 3 → Bool) (a : k) :
    (cellRing k m).symm (C a) = constants k (openChart k m) a := by
  have e : chartPresentation (embedding k) (chartIndex m) (C a) = constants k (openChart k m) a :=
    chartPresentation_C (embedding k) (chartIndex m) a
  exact ((cellRing k m).symm_apply_eq.mpr (substitution_C k m a).symm).trans e

private noncomputable def cellAlgebra (m : Fin 3 → Bool) :
    letI := ((base k).appLE ⊤ (openChart k m) le_top).hom.toAlgebra
    MvPolynomial (Fin 6) Γ(Spec (.of k),⊤) ≃ₐ[Γ(Spec (.of k),⊤)]
      Γ((lagrangianIdeal k).subscheme,openChart k m) := by
  letI := ((base k).appLE ⊤ (openChart k m) le_top).hom.toAlgebra
  let c := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  refine AlgEquiv.ofRingEquiv (f := (MvPolynomial.mapEquiv (Fin 6) c).trans (cellRing k m).symm) ?_
  intro a
  change (cellRing k m).symm (MvPolynomial.map c.toRingHom (C a)) = _
  rw [map_C, cellRing_C]
  change ((base k).appLE ⊤ _ le_top).hom (c.symm (c a)) = _
  rw [c.symm_apply_apply]
  rfl

/-- The coordinate differentials give a basis for the actual sixth exterior
power on each of the eight affine charts. -/
theorem frame_basis (m : Fin 3 → Bool) :
    Function.Bijective (fun r : Γ((lagrangianIdeal k).subscheme,openChart k m) => r • frame k m) := by
  letI := ((base k).appLE ⊤ (openChart k m) le_top).hom.toAlgebra
  let e := cellAlgebra k m
  have gen := topForm_generates (base k) (U := openChart k m) (isAffineOpen_subschemeChart (embedding k) (chartIndex m))
    (isAffineOpen_top (Spec (.of k))) le_top e.symm
  have hx (i : Fin 6) : e (X i) = localCoordinates k m i := by
    change (cellRing k m).symm (MvPolynomial.map _ (X i)) = _
    rw [map_X]
    rfl
  have coords : (fun i : Fin 6 => e.symm.symm (X i)) = localCoordinates k m :=
    funext (fun i => hx i)
  exact (congrArg (fun w : Fin 6 → Γ((lagrangianIdeal k).subscheme,openChart k m) =>
    Function.Bijective (fun r : Γ((lagrangianIdeal k).subscheme,openChart k m) =>
      r • topForm (base k) w)) coords).mp gen

theorem chart_unit (m : Fin 3 → Bool) (r : Γ((lagrangianIdeal k).subscheme,openChart k m))
    (hr : IsUnit r) : ∃ a : kˣ, constants k (openChart k m) a.val = r := by
  let e := cellRing k m
  obtain ⟨a,ha,h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (hr.map e.toMonoidHom)
  refine ⟨ha.unit, ?_⟩
  rw [ha.unit_spec, ← cellRing_C]
  exact e.symm_apply_eq.mpr h.symm

theorem volume_transition :
    (omega k).val.map (homOfLE (show overlap k ≤ openChart k (mask true) from inf_le_right)).op
        (frame k (mask true)) =
      (zRatio k)^4 • (show Γ(omega k,overlap k) from (omega k).val.map
        (homOfLE (show overlap k ≤ openChart k (mask false) from inf_le_left)).op (frame k (mask false))) := by
  have affine : IsAffineOpen (overlap k) := by
    change IsAffineOpen (embedding k ⁻¹ᵁ (Proj.basicOpen (polyGrading k 13) (X (0 : Fin 14)) ⊓
      Proj.basicOpen (polyGrading k 13) (X 1)))
    rw [← Proj.basicOpen_mul]
    apply IsAffineOpen.preimage
    exact Proj.isAffineOpen_basicOpen (polyGrading k 13) _ (SetLike.mul_mem_graded
      (X_mem_degree_one k (0 : Fin 14)) (X_mem_degree_one k (1 : Fin 14))) (by decide : 0 < 1+1)
  have r := topForm_restrict (base k) (show overlap k ≤ openChart k (mask true) from inf_le_right)
    (localCoordinates k (mask true))
  have l := topForm_restrict (base k) (show overlap k ≤ openChart k (mask false) from inf_le_left)
    (localCoordinates k (mask false))
  exact r.trans ((congrArg (topForm (base k) (U := overlap k)) (coordinate_change k)).trans
    ((volume (base k) affine _ _ (zRatio_inverse k)).trans (congrArg ((zRatio k)^4 • ·) l.symm)))

end FanoThreefolds.PanelE.GenusNine.Adjacent
