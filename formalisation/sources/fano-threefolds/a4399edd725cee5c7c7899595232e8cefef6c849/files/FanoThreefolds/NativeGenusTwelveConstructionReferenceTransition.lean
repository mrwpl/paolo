import FanoThreefolds.NativeGenusTwelveConstructionReferenceVolumes

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_restrict)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Replace the first column of 013 by 2 or 5, preserving the order. -/
def uColumn : Column := ⟨![2,1,3],by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩
def dColumn : Column := ⟨![5,1,3],by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩

section
variable {R : Type u} [CommRing R]

theorem p_to_q (b v w : R) : Grassmannian.plucker (pFrame b v w) q = w := by
  rw [← minorAt_column]
  change minorAt _ 0 1 3 = _
  simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,pFrame]

theorem p_to_u (b v w : R) : Grassmannian.plucker (pFrame b v w) uColumn = -2 * b := by
  rw [← minorAt_column]
  change minorAt _ 2 1 3 = _
  simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,pFrame]
  <;> ring

theorem p_to_d (b v w : R) :
    Grassmannian.plucker (pFrame b v w) dColumn =
      (2 * b * v - w * (w * b - v^2)) * w - 4 * b^2 := by
  rw [← minorAt_column]
  change minorAt _ 5 1 3 = _
  simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,pFrame]
  <;> ring

theorem q_to_u (u v w d : R) : Grassmannian.plucker (qFrame u v w d) uColumn = u := by
  rw [← minorAt_column]
  change minorAt _ 2 1 3 = _
  simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,qFrame]

theorem q_to_v (u v w d : R) : Grassmannian.plucker (qFrame u v w d) nearColumn = v := by
  rw [← minorAt_column]
  change minorAt _ 0 2 3 = _
  simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,qFrame]

theorem q_to_d (u v w d : R) : Grassmannian.plucker (qFrame u v w d) dColumn = d := by
  rw [← minorAt_column]
  change minorAt _ 5 1 3 = _
  simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,qFrame]

end

variable (k : Type u) [Field k]

abbrev onLeft := left k ∘ pCoords k

theorem left_ratio (c : Column) :
    left k (ratio (inclusion k) p c) =
      Grassmannian.plucker (pFrame (onLeft k 0) (onLeft k 1) (onLeft k 2)) c := by
  let φ := (left k).comp (pRead k).symm.toRingHom
  have h := congrArg φ (pRead_minor k c)
  have eq : φ (pRead k (ratio (inclusion k) p c)) = left k (ratio (inclusion k) p c) :=
    congrArg (left k) ((pRead k).symm_apply_apply _)
  rw [eq,← Grassmannian.plucker_map,pModel,pFrame_map] at h
  exact h

theorem inverse_rule : inversePivot k * onLeft k 2 = 1 := by
  have t : inversePivot k * left k (ratio (inclusion k) p q) =
      left k (ratio (inclusion k) p p) :=
    ratio_transition (inclusion k) (position p) (position q) (position p)
  rw [left_ratio,left_ratio,p_to_q,(pFrame_normalized _ _ _).self_minor] at t
  exact t

theorem right_ratio (v : Column) :
    right k (ratio (inclusion k) q v) =
      Grassmannian.plucker (pFrame (onLeft k 0) (onLeft k 1) (onLeft k 2)) v * inversePivot k := by
  have h : right k (ratio (inclusion k) q v) * left k (ratio (inclusion k) p q) =
      left k (ratio (inclusion k) p v) :=
    ratio_transition (inclusion k) (position p) (position q) (position v)
  rw [left_ratio,left_ratio,p_to_q] at h
  rw [← h,mul_assoc,mul_comm (onLeft k 2),inverse_rule,mul_one]

theorem right_u : right k (qCoord k 0) = -2 * onLeft k 0 * inversePivot k := by
  have h := qRead_minor k uColumn
  rw [qModel,q_to_u] at h
  rw [qCoord,← h,RingEquiv.symm_apply_apply,right_ratio,p_to_u]

theorem right_v : right k (qCoord k 1) = -onLeft k 1 * inversePivot k := by
  have h := qRead_minor k nearColumn
  rw [qModel,q_to_v] at h
  rw [qCoord,← h,RingEquiv.symm_apply_apply,right_ratio,near_minor]

theorem right_w : right k (qCoord k 2) = inversePivot k := by
  rw [← q_boundary_pivot] <;> rfl

theorem right_d : right k (qCoord k 3) = exchange (onLeft k) (inversePivot k) 2 := by
  have h := qRead_minor k dColumn
  rw [qModel,q_to_d] at h
  rw [qCoord,← h,RingEquiv.symm_apply_apply,right_ratio,p_to_d]
  let x := onLeft k
  let z := inversePivot k
  change ( (2 * x 0 * x 1 - x 2 * (x 2 * x 0 - x 1 ^ 2)) * x 2 - 4 * x 0 ^ 2) * z =
    (x 0 + x 0) * x 1 - x 2 * (x 2 * x 0 - x 1 * x 1) - (x 0 + x 0) * z * (x 0 + x 0)
  have hz : z * x 2 = 1 := inverse_rule k
  linear_combination (2 * x 0 * x 1 - x 2 * (x 2 * x 0 - x 1 ^ 2)) * hz

theorem coord_change : right k ∘ qCoords k = exchange (onLeft k) (inversePivot k) := by
  funext i
  fin_cases i
  · exact right_v k
  · exact right_w k
  · exact right_d k

theorem delta_change : right k (qDelta k) =
    delta (-2 * onLeft k 0 * inversePivot k) (-onLeft k 1 * inversePivot k) (inversePivot k) := by
  have h : qDelta k = delta (qCoord k 0) (qCoord k 1) (qCoord k 2) := by
    simp [qDelta,pivotDelta,delta,qCoord,map_ofNat]
  rw [h]
  simp [delta,right_u,right_v,right_w,map_ofNat]

theorem overlap_affine : IsAffineOpen (W k) := by
  change IsAffineOpen (inclusion k ⁻¹ᵁ (Proj.basicOpen (polyGrading k orderedDimension) (X (position p)) ⊓
    Proj.basicOpen (polyGrading k orderedDimension) (X (position q))))
  rw [← Proj.basicOpen_mul]
  apply IsAffineOpen.preimage
  exact Proj.isAffineOpen_basicOpen (polyGrading k orderedDimension) _ (SetLike.mul_mem_graded
    (X_mem_degree_one k (position p)) (X_mem_degree_one k (position q))) (by decide : 0 < 1+1)

/-- Exchange on the actual projective overlap, retaining the unit factor
along the boundary instead of assuming a basis on the q-hypersurface. -/
theorem volume_transition :
    (omega k).val.map (homOfLE (show W k ≤ V k from inf_le_right)).op (qVolume k) =
      (inversePivot k * right k (-qDelta k)) • (show Γ(omega k,W k) from (omega k).val.map
        (homOfLE (show W k ≤ U k from inf_le_left)).op (pVolume k)) := by
  have a := topForm_restrict (structureMap k) (show W k ≤ V k from inf_le_right) (qCoords k)
  have b := topForm_restrict (structureMap k) (show W k ≤ U k from inf_le_left) (pCoords k)
  rw [map_neg,delta_change]
  exact a.trans ((congrArg (topForm (structureMap k) (U := W k)) (coord_change k)).trans
    ((exchange_volume (structureMap k) (overlap_affine k) (onLeft k) (inversePivot k)
      (inverse_rule k)).trans (congrArg ((inversePivot k *
        (-delta (-2 * onLeft k 0 * inversePivot k) (-onLeft k 1 * inversePivot k)
          (inversePivot k))) • ·) b.symm)))

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
