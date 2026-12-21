import FanoThreefolds.NativeGenusTwelveConstructionReferenceDegree
import FanoThreefolds.NativeGenusTwelveConstructionReferenceDerivations
import FanoThreefolds.NativeGenusTwelveConstructionReferenceVolumeTest
import FanoThreefolds.PanelEPointProjAtlasTransitions

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_generates)
open FanoThreefolds.PanelB (resRing)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

abbrev U := cell (inclusion k) p
abbrev V := cell (inclusion k) q
abbrev W := intersectChart (inclusion k) (position p) (position q)
abbrev left := leftRes (inclusion k) (position p) (position q)
abbrev right := rightRes (inclusion k) (position p) (position q)
abbrev inversePivot := right k (ratio (inclusion k) q p)
abbrev omega := Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (structureMap k)) 3

def pCoords (i : Fin 3) := (pRead k).symm (pX k i)
def qCoord (i : Fin 4) := (qRead k).symm (qX k i)
def qCoords (i : Fin 3) := qCoord k i.succ
def qDelta := (qRead k).symm (pivotDelta k)
abbrev pVolume := topForm (structureMap k) (U := U k) (pCoords k)
abbrev qVolume := topForm (structureMap k) (U := V k) (qCoords k)

def constants (T : (member k).Opens) : k →+* Γ(member k,T) :=
  ((structureMap k).appLE ⊤ T le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

theorem constants_res {A B : (member k).Opens} (h : B ≤ A) (c : k) :
    resRing h (constants k A c) = constants k B c :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    ((structureMap k).appLE_map (le_top : A ≤ _) (homOfLE h).op)) _

theorem p_inverse_C (a : k) : (pRead k).symm (C a) = constants k (U k) a :=
  ((pRead k).symm_apply_eq.mpr (pRead_C k a).symm).trans
    (chartPresentation_C (inclusion k) (position p) a)

theorem p_unit (x : cellRing k p) (hx : IsUnit x) :
    ∃ a : kˣ, constants k (U k) a.val = x := by
  have u : IsUnit (pRead k x) := hx.map (pRead k).toMonoidHom
  obtain ⟨a,ha,h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u
  refine ⟨ha.unit,?_⟩
  rw [ha.unit_spec,← p_inverse_C]
  exact (pRead k).symm_apply_eq.mpr h.symm

def pAlgebra :
    letI := ((structureMap k).appLE ⊤ (U k) le_top).hom.toAlgebra
    MvPolynomial (Fin 3) Γ(Spec (.of k),⊤) ≃ₐ[Γ(Spec (.of k),⊤)] Γ(member k,U k) := by
  letI := ((structureMap k).appLE ⊤ (U k) le_top).hom.toAlgebra
  let c := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let e := (Equiv.ulift : Vars.{u} 3 ≃ Fin 3).symm
  refine AlgEquiv.ofRingEquiv (f := ((MvPolynomial.mapEquiv (Fin 3) c).trans
    (renameEquiv k e).toRingEquiv).trans (pRead k).symm) ?_
  intro a
  change (pRead k).symm (rename e (MvPolynomial.map c.toRingHom (C a))) = _
  rw [MvPolynomial.map_C,rename_C,p_inverse_C]
  change ((structureMap k).appLE ⊤ (U k) le_top).hom (c.symm (c a)) = _
  rw [c.symm_apply_apply] <;> rfl

theorem p_basis : Function.Bijective (fun r : Γ(member k,U k) => r • pVolume k) := by
  letI := ((structureMap k).appLE ⊤ (U k) le_top).hom.toAlgebra
  let c := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let e := (Equiv.ulift : Vars.{u} 3 ≃ Fin 3).symm
  have hx : (fun i : Fin 3 => pAlgebra k (X i)) = pCoords k := by
    funext i
    change (pRead k).symm (rename e (MvPolynomial.map c.toRingHom (X i))) = _
    rw [MvPolynomial.map_X,rename_X] <;> rfl
  have h := topForm_generates (structureMap k) (U := U k)
    (isAffineOpen_subschemeChart (inclusion k) (position p))
    (isAffineOpen_top (Spec (.of k))) le_top (pAlgebra k).symm
  exact (congrArg (fun xs : Fin 3 → Γ(member k,U k) =>
    Function.Bijective (fun r : Γ(member k,U k) => r • topForm (structureMap k) xs)) hx).mp h

private theorem det_scalar_three {R : Type u} [CommRing R] (d : R) (m : Fin 3 → Fin 3 → R)
    (hm : ∀ i j, m i j = if i = j then d else 0) : (Matrix.of m).det = d^3 := by
  have h : Matrix.of m = Matrix.diagonal (fun _ : Fin 3 => d) := by
    ext i j
    rw [Matrix.of_apply,Matrix.diagonal_apply]
    exact hm i j
  simp only [h,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem q_test :
    ∃ L : Γ(omega k,V k) →ₗ[Γ(member k,V k)] Γ(member k,V k),
      L (qVolume k) = (qDelta k)^3 := by
  letI := ((structureMap k).appLE ⊤ (V k) le_top).hom.toAlgebra
  let b := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have comm : ∀ a, qRead k (algebraMap Γ(Spec (.of k),⊤) Γ(member k,V k) (b a)) =
      algebraMap k (QRing k) a := by
    intro a
    exact (congrArg (qRead k) (chartPresentation_C (inclusion k) (position q) a).symm).trans
      (qRead_C k a)
  let D := fun j => transferDerivation b (qRead k) comm (tangentQuotient k j)
  have val (i j : Fin 3) : D j (qCoords k i) = if i = j then qDelta k else 0 := by
    change (qRead k).symm (tangentQuotient k j (qRead k ((qRead k).symm (qX k i.succ)))) = _
    rw [RingEquiv.apply_symm_apply,tangentQuotient_coord]
    split <;> simp [qDelta]
  obtain ⟨L,hL⟩ := volume_test (structureMap k)
    (isAffineOpen_subschemeChart (inclusion k) (position q))
    (isAffineOpen_top (Spec (.of k))) le_top (qCoords k) D
  exact ⟨L,hL.trans (det_scalar_three (R := Γ(member k,V k)) (qDelta k)
    (fun i j => D j (qCoords k i)) val)⟩

theorem q_boundary_pivot : ratio (inclusion k) q p = qCoord k 2 := by
  apply (qRead k).injective
  rw [qRead_minor,qModel,p_minor_qFrame,qCoord,RingEquiv.apply_symm_apply]

abbrev evaluateBoundary := (bEval k).comp (qRead k).toRingHom

theorem boundary_pivot_zero : evaluateBoundary k (ratio (inclusion k) q p) = 0 := by
  change bEval k (qRead k (ratio (inclusion k) q p)) = 0
  rw [q_boundary_pivot,qCoord,RingEquiv.apply_symm_apply]
  exact bEval_X k 2

theorem boundary_delta_one : evaluateBoundary k (qDelta k) = 1 := by
  change bEval k (qRead k ((qRead k).symm (pivotDelta k))) = _
  rw [RingEquiv.apply_symm_apply,pivotDelta,delta]
  have hz : bEval k (qX k 2) = 0 := bEval_X k 2
  simp [hz]

theorem q_primitive (y : Γ(omega k,V k)) :
    qVolume k ≠ ratio (inclusion k) q p • y := by
  obtain ⟨L,hL⟩ := q_test k
  intro h
  rw [h,map_smul,smul_eq_mul] at hL
  have eq := congrArg (evaluateBoundary k) hL
  rw [map_mul,boundary_pivot_zero,zero_mul,map_pow,boundary_delta_one,one_pow] at eq
  exact zero_ne_one eq

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
