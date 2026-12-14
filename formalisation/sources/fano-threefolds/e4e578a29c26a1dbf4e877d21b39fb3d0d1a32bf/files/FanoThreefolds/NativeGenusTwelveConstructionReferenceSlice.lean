import FanoThreefolds.NativeGenusTwelveConstructionReferenceCharts

open AlgebraicGeometry
universe u v
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

/-- The affine part of the boundary p=0, with q normalized to one. -/
def boundaryFrame (v d : R) : Frame R := qFrame (-2 * v ^ 2) v 0 d

theorem boundaryFrame_conditions (v d : R) : Conditions (boundaryFrame v d) := by
  apply qFrame_conditions
  unfold relation
  ring

theorem p_minor_qFrame (u v w d : R) :
    Grassmannian.plucker (qFrame u v w d) p = w := by
  rw [← minorAt_column]
  change minorAt _ 0 1 2 = w
  simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply, qFrame]

theorem q_minor_qFrame (u v w d : R) :
    Grassmannian.plucker (qFrame u v w d) q = 1 := by
  rw [← minorAt_column]
  change minorAt _ 0 1 3 = 1
  simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply, qFrame]

theorem p_minor_normalized {M : Frame R} (pivot : Normalized M q) :
    Grassmannian.plucker M p = M 2 2 := by
  have a : M 0 0 = 1 := pivot 0 0
  have b : M 0 1 = 0 := pivot 0 1
  have c : M 1 0 = 0 := pivot 1 0
  have d : M 1 1 = 1 := pivot 1 1
  have e : M 2 0 = 0 := pivot 2 0
  have f : M 2 1 = 0 := pivot 2 1
  rw [← minorAt_column]
  change minorAt M 0 1 2 = _
  simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply, a,b,c,d,e,f]

def rValue (v d : R) : R := d ^ 2 - 20 * v ^ 5 * d + 32 * v ^ 10

def residual (v d : R) : R := 4 * v ^ 6 * d - 224 * v ^ 11 - 1

theorem r_minor_boundary (v d : R) :
    Grassmannian.plucker (boundaryFrame v d) r = rValue v d := by
  rw [← minorAt_column]
  change minorAt _ 3 5 6 = _
  simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply, boundaryFrame, qFrame, rValue]
  <;> ring

theorem s_minor_boundary (v d : R) :
    Grassmannian.plucker (boundaryFrame v d) s = 1 + residual v d - v * rValue v d := by
  rw [← minorAt_column]
  change minorAt _ 4 5 6 = _
  simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply, boundaryFrame, qFrame, residual, rValue]
  <;> ring

/-- The slice by p, r and s-q has one free coordinate with this relation. -/
def slicePolynomial (v : R) : R := 32768 * v ^ 22 + 368 * v ^ 11 + 1

def sliceEntry (v : R) : R := -36 * v ^ 5 - 8192 * v ^ 16

def sliceFrame (v : R) := boundaryFrame v (sliceEntry v)

theorem sliceEntry_eq {v d : R} (hr : rValue v d = 0) (hs : residual v d = 0) :
    d = sliceEntry v := by
  unfold rValue at hr
  unfold residual at hs
  unfold sliceEntry
  linear_combination 4 * v ^ 6 * hr - (d + 36 * v ^ 5) * hs

theorem rValue_sliceEntry (v : R) :
    rValue v (sliceEntry v) = 2048 * v ^ 10 * slicePolynomial v := by
  unfold rValue sliceEntry slicePolynomial
  ring

theorem residual_sliceEntry (v : R) :
    residual v (sliceEntry v) = -slicePolynomial v := by
  unfold residual sliceEntry slicePolynomial
  ring

def SliceConditions (M : Frame R) : Prop :=
  Conditions M ∧ Grassmannian.plucker M p = 0 ∧ Grassmannian.plucker M r = 0 ∧
    Grassmannian.plucker M s = Grassmannian.plucker M q

theorem sliceFrame_satisfies {v : R} (h : slicePolynomial v = 0) :
    SliceConditions (sliceFrame v) := by
  refine ⟨boundaryFrame_conditions _ _, p_minor_qFrame _ _ _ _, ?_, ?_⟩
  · rw [sliceFrame,r_minor_boundary,rValue_sliceEntry,h,mul_zero]
  · rw [sliceFrame,s_minor_boundary,rValue_sliceEntry,residual_sliceEntry,h]
    simp only [mul_zero, neg_zero, add_zero, sub_zero]
    exact (q_minor_qFrame _ _ _ _).symm

/-- Elimination in the whole coordinate ring, with no extraction of roots or
division by a coordinate. -/
theorem sliceFrame_recover {M : Frame R} (pivot : Normalized M q) (cut : SliceConditions M) :
    M = sliceFrame (M 1 2) ∧ slicePolynomial (M 1 2) = 0 := by
  obtain ⟨cond,hp,hr,hs⟩ := cut
  have hz := (p_minor_normalized pivot).symm.trans hp
  have e : M = boundaryFrame (M 1 2) (M 0 5) := qFrame_boundary pivot cond hz
  have hr' : rValue (M 1 2) (M 0 5) = 0 := by
    rw [e,r_minor_boundary] at hr
    exact hr
  have hs' : residual (M 1 2) (M 0 5) = 0 := by
    rw [e,s_minor_boundary,hr'] at hs
    have hq : Grassmannian.plucker (boundaryFrame (M 1 2) (M 0 5)) q = 1 :=
      q_minor_qFrame _ _ _ _
    rw [hq] at hs
    linear_combination hs
  have hd := sliceEntry_eq hr' hs'
  refine ⟨e.trans (congrArg (boundaryFrame (M 1 2)) hd), ?_⟩
  rw [hd,residual_sliceEntry] at hs'
  exact neg_eq_zero.mp hs'

theorem sliceFrame_map (φ : R →+* S) (v : R) : (sliceFrame v).map φ = sliceFrame (φ v) := by
  rw [sliceFrame,boundaryFrame,qFrame_map]
  simp [sliceFrame,boundaryFrame,sliceEntry,map_ofNat]

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
