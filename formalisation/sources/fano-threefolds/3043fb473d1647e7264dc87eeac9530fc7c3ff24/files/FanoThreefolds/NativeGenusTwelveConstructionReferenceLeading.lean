import FanoThreefolds.NativeGenusTwelveConstructionReferenceNet

open AlgebraicGeometry
universe u

namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

variable {R : Type u} [CommRing R]

theorem minorAt_mul (D : Matrix (Fin 3) (Fin 3) R) (M : Frame R) (i j k : Fin 7) :
    minorAt (D * M) i j k = D.det * minorAt M i j k := by
  unfold minorAt
  rw [← Matrix.det_mul]
  rfl

theorem contractedMinor_mul (D : Matrix (Fin 3) (Fin 3) R) (M : Frame R) (B : Form R)
    (c : Fin 7) : contractedMinor B (D * M) c = D.det * contractedMinor B M c := by
  unfold contractedMinor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  by_cases hv : v 0 < v 1 ∧ v 2 = c
  · rw [if_pos hv,if_pos hv,Grassmannian.plucker_mul]
    ring
  · simp [hv]

/-- The reference equations are invariant under a change of frame.
The new frame is given in a normalized chart. -/
theorem Conditions.changeFrame {M : Frame R} (h : Conditions M) (D : Matrix (Fin 3) (Fin 3) R)
    (cols : Fin 3 → Fin 7)
    (pivot : ∀ i j : Fin 3, (D * M) i (cols j) = if i = j then 1 else 0) :
    Conditions (D * M) := by
  have rows := (conditions_iff M).mp h
  apply (conditions_iff _).mpr
  rintro ⟨t,a⟩
  have h01 : rowPair (net R t) M 0 1 = 0 := rows (t,0)
  have h02 : rowPair (net R t) M 0 2 = 0 := rows (t,1)
  have h12 : rowPair (net R t) M 1 2 = 0 := rows (t,2)
  have hz (j : Fin 3) : contractedMinor (net R t) (D * M) (cols j) = 0 := by
    rw [contractedMinor_mul,contractedMinor_eq,h01,h02,h12]
    simp
  fin_cases a
  · change rowPair (net R t) (D * M) 0 1 = 0
    simpa [contractedMinor_eq,pivot] using hz 2
  · change rowPair (net R t) (D * M) 0 2 = 0
    simpa [contractedMinor_eq,pivot] using hz 1
  · change rowPair (net R t) (D * M) 1 2 = 0
    simpa [contractedMinor_eq,pivot] using hz 0

structure Leading (M : Frame R) (a : Fin 3) (i : Fin 7) : Prop where
  self : M a i = 1
  earlier : ∀ b : Fin 7, b < i → M a b = 0

def weight (i j k : Fin 7) := 3 * i.val + 2 * j.val + k.val

/-- A minimal weighted minor has strictly increasing columns. -/
theorem minimum_minor {M : Frame R} (rank : ∃ v : Column, Grassmannian.plucker M v ≠ 0) :
    ∃ i j k : Fin 7, i < j ∧ j < k ∧ minorAt M i j k ≠ 0 ∧
      ∀ x y z, minorAt M x y z ≠ 0 → weight i j k ≤ weight x y z := by
  classical
  let W := (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)).filter
    (fun t => minorAt M t.1 t.2.1 t.2.2 ≠ 0)
  have ne : W.Nonempty := by
    obtain ⟨v,hv⟩ := rank
    refine ⟨(v 0,v 1,v 2),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact (minorAt_column M v).trans_ne hv
  obtain ⟨⟨i,j,k⟩,mem,least⟩ := W.exists_min_image (fun t => weight t.1 t.2.1 t.2.2) ne
  have nz : minorAt M i j k ≠ 0 := (Finset.mem_filter.mp mem).2
  have low (x y z : Fin 7) (h : minorAt M x y z ≠ 0) : weight i j k ≤ weight x y z :=
    least (x,y,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hij : i ≠ j := by
    rintro rfl
    apply nz
    simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply] <;> ring
  have hjk : j ≠ k := by
    rintro rfl
    apply nz
    simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply] <;> ring
  have h1 : minorAt M j i k = -minorAt M i j k := by
    simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply] <;> ring
  have h2 : minorAt M i k j = -minorAt M i j k := by
    simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply] <;> ring
  have ij := low j i k (h1.trans_ne (neg_ne_zero.mpr nz))
  have jk := low i k j (h2.trans_ne (neg_ne_zero.mpr nz))
  unfold weight at ij jk
  exact ⟨i,j,k,by omega,by omega,nz,low⟩

/-- Normalize at the least minor. Each pivot is now the first nonzero
entry of its row. No smoothness or reducedness of a parameter space is used. -/
theorem leading_frame {K : Type u} [Field K] (M : Frame K)
    (rank : ∃ v : Column, Grassmannian.plucker M v ≠ 0) (cond : Conditions M) :
    ∃ (i j k : Fin 7) (D : Matrix (Fin 3) (Fin 3) K),
      i < j ∧ j < k ∧ minorAt M i j k ≠ 0 ∧ D.det ≠ 0 ∧ Conditions (D * M) ∧
      Leading (D * M) 0 i ∧ Leading (D * M) 1 j ∧ Leading (D * M) 2 k := by
  obtain ⟨i,j,k,ij,jk,nz,least⟩ := minimum_minor rank
  let c : Fin 3 → Fin 7 := ![i,j,k]
  let A := M.submatrix id c
  let D := A⁻¹
  let N := D * M
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr nz
  have normal : N.submatrix id c = 1 := (show N.submatrix id c = D * A from rfl).trans
    (A.nonsing_inv_mul unit)
  have pivot (a b : Fin 3) : N a (c b) = if a = b then 1 else 0 :=
    (congrFun (congrFun normal a) b).trans (Matrix.one_apply (i := a) (j := b))
  have low (x y z : Fin 7) (h : weight x y z < weight i j k) : minorAt N x y z = 0 := by
    have e : minorAt M x y z = 0 := by
      by_contra ne
      exact (not_le_of_gt h) (least x y z ne)
    exact (minorAt_mul D M x y z).trans (by rw [e,mul_zero])
  have a0 : N 0 i = 1 := pivot 0 0
  have a1 : N 1 i = 0 := pivot 1 0
  have a2 : N 2 i = 0 := pivot 2 0
  have b0 : N 0 j = 0 := pivot 0 1
  have b1 : N 1 j = 1 := pivot 1 1
  have b2 : N 2 j = 0 := pivot 2 1
  have c0 : N 0 k = 0 := pivot 0 2
  have c1 : N 1 k = 0 := pivot 1 2
  have c2 : N 2 k = 1 := pivot 2 2
  refine ⟨i,j,k,D,ij,jk,nz,(A.isUnit_nonsing_inv_det unit).ne_zero,
    cond.changeFrame D c pivot,⟨a0,?_⟩,⟨b1,?_⟩,⟨c2,?_⟩⟩
  · intro x hx
    have v := low x j k (by unfold weight; omega)
    simpa [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,b0,b1,b2,c0,c1,c2] using v
  · intro x hx
    have v := low i x k (by unfold weight; omega)
    simpa [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,a0,a1,a2,c0,c1,c2] using v
  · intro x hx
    have v := low i j x (by unfold weight; omega)
    simpa [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,a0,a1,a2,b0,b1,b2] using v

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
