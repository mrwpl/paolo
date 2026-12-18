import FanoThreefolds.NativeGenusSevenConstructionOrthogonalChartFamilies
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix Submodule
open scoped Matrix
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
variable {K : Type*} [Field K]

/-- The dimension of the intersection of the row space with the second
coordinate maximal isotropic plane, expressed as the nullity of the first
coordinate projection in a full-rank frame. -/
noncomputable def oppositeNullity (M : Matrix (Fin 5) (Fin 10) K) : ℕ :=
  5 - (M.submatrix id e).rank

private theorem polar_row (M : Matrix (Fin 5) (Fin 10) K) (iso : TotallyIsotropic M)
    (w : Fin 5 → K) (r : Fin 5) : splitPolar (w ᵥ* M) (M r) = 0 := by
  let v : Fin 5 → K := Pi.single r 1
  have row : v ᵥ* M = M r := by
    funext j
    simp [v,Matrix.vecMul,dotProduct,Pi.single_apply]
  have h := iso (w+v)
  rw [Matrix.add_vecMul,norm_add,iso w,iso v,zero_add,zero_add,row] at h
  exact h

/-- A full-rank isotropic matrix admits a transversal basis over its own field.
The number of second-half pivots in this basis is exactly the nullity of the
first coordinate projection. In particular the sign of the component is read
from the original plane even when the given native frame is not transversal. -/
theorem exists_transversal_of_isotropic (M : Matrix (Fin 5) (Fin 10) K)
    (c₀ : Fin 5 → Fin 10) (normalized : ∀ r i, M r (c₀ i) = if r=i then 1 else 0)
    (iso : TotallyIsotropic M) :
    ∃ m : Fin 5 → Bool, IsUnit (M.submatrix id (chosen m)).det ∧
      (Finset.univ.filter (fun i => m i = true)).card = oppositeNullity M := by
  classical
  let A (i : Fin 5) : Fin 5 → K := fun r => M r (e i)
  obtain ⟨J,_,_,spanJ,indJ⟩ := exists_linearIndepOn_extension (v := A)
    (linearIndepOn_empty K A) (Set.empty_subset (Set.univ : Set (Fin 5)))
  have inSpan (i : Fin 5) : A i ∈ span K (A '' J) := spanJ ⟨i,Set.mem_univ i,rfl⟩
  let m : Fin 5 → Bool := fun i => decide (i ∉ J)
  let B := M.submatrix id (chosen m)
  have kernel (w : Fin 5 → K) (hz : w ᵥ* B = 0) : w = 0 := by
    let u := w ᵥ* M
    have good (i : Fin 5) : u (chosen m i) = 0 := congrFun hz i
    have dotJ (i : Fin 5) (hi : i ∈ J) : u (e i) = 0 := by
      simpa [chosen,m,hi] using good i
    have yoff (i : Fin 5) (hi : i ∉ J) : u (f i) = 0 := by
      simpa [chosen,m,hi] using good i
    let l : (Fin 5 → K) →ₗ[K] K := dotProductBilin K K w
    have sub : span K (A '' J) ≤ LinearMap.ker l := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact dotJ i hi
    have ez (i : Fin 5) : u (e i) = 0 := sub (inSpan i)
    have allsum : ∑ i : Fin 5, u (f i) • A i = 0 := by
      funext r
      have h := polar_row M iso w r
      change ∑ i, (u (e i) * M r (f i) + u (f i) * M r (e i)) = 0 at h
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,A,ez,zero_mul,zero_add] using h
    have otherSum : ∑ i : {a : Fin 5 // a ∉ J}, u (f i.val) • A i.val = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [yoff _ i.property, zero_smul])
    have split := Fintype.sum_subtype_add_sum_subtype (fun i : Fin 5 => i ∈ J) (fun i => u (f i) • A i)
    rw [otherSum,add_zero,allsum] at split
    have yz (i : Fin 5) : u (f i) = 0 := by
      by_cases hi : i ∈ J
      · exact Fintype.linearIndependent_iff.mp indJ (fun a : J => u (f a.val)) split ⟨i,hi⟩
      · exact yoff i hi
    have all (a : Fin 10) : u a = 0 := by
      have h : a = e (pair a) ∨ a = f (pair a) := by fin_cases a <;> decide
      exact h.elim (fun t => (congrArg u t).trans (ez _)) (fun t => (congrArg u t).trans (yz _))
    funext i
    have hv : u (c₀ i) = w i := by simp [u,Matrix.vecMul,dotProduct,normalized]
    exact hv.symm.trans (all _)
  have bij : Function.Injective B.vecMul := by
    intro w v eqn
    apply sub_eq_zero.mp
    apply kernel
    exact (B.vecMulLinear.map_sub w v).trans (sub_eq_zero.mpr eqn)
  have unitB : IsUnit B := (Matrix.vecMul_injective_iff_isUnit (A := B)).mp bij
  refine ⟨m,(Matrix.isUnit_iff_isUnit_det B).mp unitB,?_⟩
  have sp : span K (A '' J) = span K (Set.range A) := le_antisymm
    (span_mono (Set.image_subset_range A J)) (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inSpan i))
  have rk : (M.submatrix id e).rank = Fintype.card J := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change Module.finrank K (span K (Set.range A)) = _
    rw [←sp,Set.image_eq_range]
    exact finrank_span_eq_card indJ
  calc
    _ = Fintype.card {i : Fin 5 // i ∉ J} :=
      (Fintype.card_of_subtype (Finset.univ.filter (fun i => m i = true)) (fun i => by simp [m])).symm
    _ = 5 - Fintype.card J := by rw [Fintype.card_subtype_compl,Fintype.card_fin]
    _ = oppositeNullity M := congrArg (5 - ·) rk.symm

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
