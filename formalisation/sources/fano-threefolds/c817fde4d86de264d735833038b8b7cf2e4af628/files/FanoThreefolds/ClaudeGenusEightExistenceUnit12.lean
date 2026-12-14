import FanoThreefolds.ClaudeGenusEightExistenceUnit11
import FanoThreefolds.NativeDeformationGenusEightExport

/-! The rational witness. The accepted eight-form test slice is Jacobian-regular on every
pivot chart; three accepted generic shortenings give five independent Jacobian-regular forms
whose cut contains the test slice. -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight (Frame.cutIdeal Frame.chartRegular)
universe u
namespace FanoThreefolds.PanelE.Claude20261209.GenusEight
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

theorem forms_independent (k : Type u) [Field k] :
    LinearIndependent k (API20261208.GenusEight.TestSlice.forms k) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let piv : Fin 8 → Fin 15 := ![1,2,3,4,8,11,13,14]
  have coefficient := congrArg
    (fun p : Lin k => p.val.coeff (Finsupp.single (piv i) 1)) hc
  fin_cases i <;> simpa (config := { decide := true })
    [Fin.sum_univ_succ, API20261208.GenusEight.TestSlice.forms,
      API20261208.GenusEight.TestSlice.coord, piv, MvPolynomial.coeff_X,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)] using coefficient

theorem shorter_independent {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m : ℕ}
    (L : Fin (m+1) → V) (s : Fin m → k) (h : LinearIndependent k L) :
    LinearIndependent k (API20261208.GenusEight.Jets.shorter L s) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  have key := h (Fin.cons (-(∑ j, g j * s j)) g) (by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [API20261208.GenusEight.Jets.shorter, smul_sub, Finset.sum_sub_distrib,
      smul_smul] at hg
    rw [neg_smul, Finset.sum_smul, ← hg]
    abel)
  simpa using key i.succ

theorem cut_shorter_le {k : Type u} [Field k] {m : ℕ} (L : Fin (m+1) → Lin k) (s : Fin m → k) :
    Frame.cutIdeal (API20261208.GenusEight.Jets.shorter L s) ≤ Frame.cutIdeal L := by
  change API20261208.GenusEight.Frame.rawGrass k ⊔
      ⨆ i, API20261208.GenusEight.Frame.rawFormIdeal k 1 (API20261208.GenusEight.Jets.shorter L s i) ≤
    API20261208.GenusEight.Frame.rawGrass k ⊔ ⨆ i, API20261208.GenusEight.Frame.rawFormIdeal k 1 (L i)
  rw [API20261208.GenusEight.Frame.sumIdeal_shorten (API20261208.GenusEight.Frame.rawFormIdeal k 1)
    API20261208.GenusEight.Frame.form_lin_cell L s]
  exact sup_le_sup_left le_sup_left _

theorem exists_regular_five (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ L₀ : Fin 5 → Lin k, Frame.chartRegular L₀ ∧ LinearIndependent k L₀ ∧
      Frame.cutIdeal L₀ ≤ Frame.cutIdeal (API20261208.GenusEight.TestSlice.forms k) := by
  obtain ⟨sm, dim⟩ := API20261208.GenusEight.TestSlice.geometry k
  have r8 : Frame.chartRegular (API20261208.GenusEight.TestSlice.forms k) :=
    API20261208.GenusEight.Frame.chartRegular_of_expected (API20261208.GenusEight.TestSlice.emb k)
      (API20261208.GenusEight.TestSlice.forms k) (Scheme.IdealSheafData.ker_subschemeι _)
      (d := 0) rfl sm dim.le
  obtain ⟨s1, r7⟩ := API20261208.GenusEight.Frame.shorten_regular (m := 7) _ r8
  obtain ⟨s2, r6⟩ := API20261208.GenusEight.Frame.shorten_regular (m := 6) _ r7
  obtain ⟨s3, r5⟩ := API20261208.GenusEight.Frame.shorten_regular (m := 5) _ r6
  refine ⟨_, r5, shorter_independent _ _ (shorter_independent _ _
    (shorter_independent _ _ (forms_independent k))), ?_⟩
  exact (cut_shorter_le _ _).trans ((cut_shorter_le _ _).trans (cut_shorter_le _ _))

theorem exists_minor_of_independent {k : Type u} [Field k] (L : Fin 5 → Lin k)
    (h : LinearIndependent k L) : ∃ s : Fin 5 ↪ Fin 15, specialize k L (minorPoly k s) ≠ 0 := by
  classical
  let M : Matrix (Fin 15) (Fin 5) k := fun j i => (L i).val.coeff (Finsupp.single j 1)
  have zero (i : Fin 5) (m : Fin 15 →₀ ℕ) (hm : ¬ ∃ j : Fin 15, Finsupp.single j 1 = m) :
      (L i).val.coeff m = 0 := by
    by_contra nz
    have total := (show (L i).val.IsHomogeneous 1 from (L i).2).degree_eq_sum_deg_support
      (mem_support_iff.mpr nz)
    obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff m).mp total.symm
    exact hm ⟨j, hj.symm⟩
  have inj : ∀ t : Fin 5 → k, M.mulVec t = 0 → t = 0 := by
    intro t ht
    have hsum : ∑ i, t i • L i = 0 := by
      apply Subtype.ext
      apply MvPolynomial.ext
      intro m
      simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero]
      change _ = (0 : k)
      by_cases hm : ∃ j : Fin 15, Finsupp.single j 1 = m
      · obtain ⟨j, rfl⟩ := hm
        have hj := congrFun ht j
        simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply] at hj
        rw [← hj]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · exact Finset.sum_eq_zero fun i _ => by rw [zero i m hm, mul_zero]
    exact funext (Fintype.linearIndependent_iff.mp h t hsum)
  obtain ⟨g, hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr inj)
  let N := LinearMap.toMatrix' g
  have inv : N * M = 1 := by
    simpa only [N,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id]
      using congrArg LinearMap.toMatrix' hg
  obtain ⟨e, he⟩ := Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_mul_eq_one M N inv
  refine ⟨e, ?_⟩
  rw [specialize_minor]
  have ht : (Matrix.of fun i j : Fin 5 => (L i).val.coeff (Finsupp.single (e j) 1)) =
      (M.submatrix e id).transpose := by
    ext i j; rfl
  rw [ht, Matrix.det_transpose]
  exact he.ne_zero

theorem witness (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] : Witness k := by
  obtain ⟨L₀, reg, lin, le⟩ := exists_regular_five k
  refine witness_of_local k L₀ (fun x hx => RChart.local_smooth_of_full k L₀ reg x hx) ?_
    (exists_minor_of_independent L₀ lin)
  obtain ⟨sm, dim⟩ := API20261208.GenusEight.TestSlice.geometry k
  have ne : Nonempty (API20261208.GenusEight.TestSlice.Z k) := by
    by_contra h
    have b := (topologicalKrullDim_eq_bot_iff_isEmpty _).2 (not_nonempty_iff.mp h)
    rw [dim] at b
    exact absurd b (by simp)
  obtain ⟨z⟩ := ne
  let y := API20261208.GenusEight.TestSlice.emb k z
  have hy : y ∈ (Frame.cutIdeal (API20261208.GenusEight.TestSlice.forms k)).support :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι _) y).mp ⟨z, rfl⟩
  have hy' : y ∈ (cutIdeal L₀).support := Scheme.IdealSheafData.support_antitone le hy
  obtain ⟨w, hw⟩ := (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (cutIdeal L₀)) y).mpr hy'
  obtain ⟨g, sq⟩ := Ring.fibre_cartesian k L₀
  refine ⟨g w, ?_⟩
  have hc := congrArg (fun m => m w) sq.w
  simp only [Scheme.Hom.comp_apply] at hc
  exact hc.trans (congrArg _ (Subsingleton.elim _ _))

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight
