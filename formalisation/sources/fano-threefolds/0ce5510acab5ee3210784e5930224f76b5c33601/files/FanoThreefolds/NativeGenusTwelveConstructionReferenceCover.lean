import FanoThreefolds.NativeGenusTwelveConstructionReferenceLeading
import FanoThreefolds.NativeGenusTwelveConstructionReferenceSlice

open AlgebraicGeometry
universe u

namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

variable {K : Type u} [Field K] [CharZero K]

/-- In the lowest possible weight of two echelon rows, the only nonzero
two-column minor is the one formed by their leading entries. -/
theorem leading_wedge {M : Frame K} {l m : Fin 3} {i j x y : Fin 7}
    (a : Leading M l i) (b : Leading M m j) (ij : i < j) (xy : x < y)
    (wt : x.val + y.val = i.val + j.val) :
    wedgeEntry M l m x y = if i = x ∧ j = y then 1 else 0 := by
  have xj : x < j := by omega
  rw [wedgeEntry,b.earlier x xj,mul_zero,sub_zero]
  split
  · rename_i h
    rw [← h.1,← h.2,a.self,b.self,one_mul]
  · have alt : x < i ∨ y < j := by omega
    rcases alt with h | h
    · rw [a.earlier x h,zero_mul]
    · rw [b.earlier y h,mul_zero]

theorem pair_avoids_weights {M : Frame K} {l m : Fin 3} {i j : Fin 7}
    (a : Leading M l i) (b : Leading M m j) (ij : i < j)
    (mm : minus M l m = 0) (zz : middle M l m = 0) (pp : plus M l m = 0) :
    i.val + j.val < 5 ∨ 7 < i.val + j.val := by
  by_contra neg
  have eq : i.val + j.val = 5 ∨ i.val + j.val = 6 ∨ i.val + j.val = 7 := by omega
  rcases eq with h | h | h
  · unfold minus at mm
    rw [leading_wedge a b ij (x := 0) (y := 5) (by decide) (by exact h.symm),
        leading_wedge a b ij (x := 1) (y := 4) (by decide) (by exact h.symm),
        leading_wedge a b ij (x := 2) (y := 3) (by decide) (by exact h.symm)] at mm
    have list : (i = 0 ∧ j = 5) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 3) := by omega
    rcases list with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at mm
  · unfold middle at zz
    rw [leading_wedge a b ij (x := 0) (y := 6) (by decide) (by exact h.symm),
        leading_wedge a b ij (x := 1) (y := 5) (by decide) (by exact h.symm),
        leading_wedge a b ij (x := 2) (y := 4) (by decide) (by exact h.symm)] at zz
    have list : (i = 0 ∧ j = 6) ∨ (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 4) := by omega
    rcases list with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at zz
  · unfold plus at pp
    rw [leading_wedge a b ij (x := 1) (y := 6) (by decide) (by exact h.symm),
        leading_wedge a b ij (x := 2) (y := 5) (by decide) (by exact h.symm),
        leading_wedge a b ij (x := 3) (y := 4) (by decide) (by exact h.symm)] at pp
    have list : (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 4) := by omega
    rcases list with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at pp

theorem leading_choices {M : Frame K} {i j k : Fin 7}
    (cond : Conditions M) (ij : i < j) (jk : j < k)
    (a : Leading M 0 i) (b : Leading M 1 j) (c : Leading M 2 k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
    (i = 3 ∧ j = 5 ∧ k = 6) ∨ (i = 4 ∧ j = 5 ∧ k = 6) := by
  have x := pair_avoids_weights a b ij cond.m01 cond.z01 cond.p01
  have y := pair_avoids_weights a c (lt_trans ij jk) cond.m02 cond.z02 cond.p02
  have z := pair_avoids_weights b c jk cond.m12 cond.z12 cond.p12
  omega

/-- Four open charts cover every field-valued point of the reference net. -/
theorem four_pivots {M : Frame K} (rank : ∃ v : Column, Grassmannian.plucker M v ≠ 0)
    (cond : Conditions M) :
    Grassmannian.plucker M p ≠ 0 ∨ Grassmannian.plucker M q ≠ 0 ∨
    Grassmannian.plucker M r ≠ 0 ∨ Grassmannian.plucker M s ≠ 0 := by
  obtain ⟨i,j,k,D,ij,jk,nz,_,h,a,b,c⟩ := leading_frame M rank cond
  rcases leading_choices h ij jk a b c with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Or.inl ((minorAt_column M p).symm.trans_ne nz)
  · exact Or.inr (Or.inl ((minorAt_column M q).symm.trans_ne nz))
  · exact Or.inr (Or.inr (Or.inl ((minorAt_column M r).symm.trans_ne nz)))
  · exact Or.inr (Or.inr (Or.inr ((minorAt_column M s).symm.trans_ne nz)))

/-- The test slice lies in the single chart q. -/
theorem slice_pivot {M : Frame K} (rank : ∃ v : Column, Grassmannian.plucker M v ≠ 0)
    (cut : SliceConditions M) : Grassmannian.plucker M q ≠ 0 := by
  obtain ⟨h,hp,hr,hs⟩ := cut
  intro hq
  rcases four_pivots rank h with a | a | a | a
  · exact a hp
  · exact a hq
  · exact a hr
  · exact a (hs.trans hq)

/-- On the simultaneous boundary p=q=0, every increasing coordinate other
than r and s vanishes. -/
theorem boundary_minor_zero {M : Frame K} (rank : ∃ v : Column, Grassmannian.plucker M v ≠ 0)
    (cond : Conditions M) (hp : Grassmannian.plucker M p = 0) (hq : Grassmannian.plucker M q = 0)
    (x y z : Fin 7) (xy : x < y) (yz : y < z)
    (nr : ¬ (x = 3 ∧ y = 5 ∧ z = 6)) (ns : ¬ (x = 4 ∧ y = 5 ∧ z = 6)) :
    minorAt M x y z = 0 := by
  obtain ⟨i,j,k,D,ij,jk,nz,unit,h,a,b,c⟩ := leading_frame M rank cond
  have late : 3 ≤ i.val ∧ j = 5 ∧ k = 6 := by
    rcases leading_choices h ij jk a b c with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact (nz ((minorAt_column M p).trans hp)).elim
    · exact (nz ((minorAt_column M q).trans hq)).elim
    · decide
    · decide
  have alt : x < i ∨ y < j := by omega
  refine (mul_eq_zero.mp (show D.det * minorAt M x y z = 0 from ?_)).resolve_left unit
  rw [← minorAt_mul]
  rcases alt with low | low
  · have h0 := a.earlier x low
    have h1 := b.earlier x (lt_trans low ij)
    have h2 := c.earlier x (lt_trans low (lt_trans ij jk))
    simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,h0,h1,h2]
  · have h1 := b.earlier x (lt_trans xy low)
    have h2 := c.earlier x (lt_trans xy (lt_trans low jk))
    have g1 := b.earlier y low
    have g2 := c.earlier y (lt_trans low jk)
    simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,h1,h2,g1,g2]

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
