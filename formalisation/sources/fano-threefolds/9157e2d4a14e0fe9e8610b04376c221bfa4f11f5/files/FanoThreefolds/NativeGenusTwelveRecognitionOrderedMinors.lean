import FanoThreefolds.NativeGenusTwelveRecognitionNativeNet

/-! All ordered graph minors are the scalar-square multiple of actual
sections. The graph columns are used in their ordered positions on the original field. -/

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open Exterior

abbrev ThreeVector (R : Type v) := Fin 3 → R

namespace Readings
variable {R : Type v} [CommRing R]

def area (p q : ThreeVector R) (i : Fin 3) : R :=
  p (nextRow i)*q (lastRow i)-p (lastRow i)*q (nextRow i)

def dot (p q : ThreeVector R) := ∑ i, p i*q i

def volume (p q r : ThreeVector R) : R := dot (area p q) r

def atD (x : Fin 3 → Fin 4 → R) (j : Fin 4) : ThreeVector R := fun i => x i j

def atP (w : R) (j : Fin 3) : ThreeVector R := fun i => if i = j then w else 0

noncomputable def columns (w : R) (x : Fin 3 → Fin 4 → R) (j : Fin 7) : ThreeVector R :=
  fun i => Net.graph w x i j

theorem columns_left (w : R) (x : Fin 3 → Fin 4 → R) (j : Fin 3) :
    columns w x (Fin.castAdd 4 j) = atP w j := by
  funext i
  simp [columns,atP,Net.graph]

theorem columns_right (w : R) (x : Fin 3 → Fin 4 → R) (j : Fin 4) :
    columns w x (Fin.natAdd 3 j) = atD x j := by
  funext i
  simp [columns,atD,Net.graph]

theorem area_D (x : Fin 3 → Fin 4 → R) (b c : Fin 4) (i : Fin 3) :
    area (atD x b) (atD x c) i = matrix (cof x i) b c := by
  rw [cof,matrix_wedge]
  simp only [area,atD] <;> ring

theorem rotate (p q r : ThreeVector R) : volume p q r = volume q r p := by
  simp [volume,dot,area,Fin.sum_univ_three,nextRow,lastRow] <;> ring

theorem reverse_first (p q r : ThreeVector R) : volume p q r = -volume q p r := by
  simp [volume,dot,area,Fin.sum_univ_three,nextRow,lastRow] <;> ring

theorem repeated (p q : ThreeVector R) : volume p p q = 0 := by
  simp [volume,dot,area,mul_comm]

theorem first_axis (w : R) (i : Fin 3) (p q : ThreeVector R) :
    volume (atP w i) p q = w*area p q i := by
  rw [rotate]
  simp [volume,dot,atP,mul_ite,mul_comm]

theorem literal (w : R) (x : Fin 3 → Fin 4 → R) (i j l : Fin 7) :
    GenusTwelve.minorAt (Net.graph w x) i j l =
      volume (columns w x i) (columns w x j) (columns w x l) := by
  simp [GenusTwelve.minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,
    columns,volume,dot,area,Fin.sum_univ_three,nextRow,lastRow] <;> ring

private theorem sorted_three {k : Type u} [Field k] [Algebra k R]
    (T : Submodule k R) (x : Fin 4 → ThreeVector R)
    (step : ∀ i j l : Fin 4, i < j → j < l → volume (x i) (x j) (x l) ∈ T)
    (i j l : Fin 4) : volume (x i) (x j) (x l) ∈ T := by
  have weak (a b c : Fin 4) (ab : a ≤ b) (bc : b ≤ c) :
      volume (x a) (x b) (x c) ∈ T := by
    rcases ab.eq_or_lt with rfl|ab
    · rw [repeated]
      exact T.zero_mem
    rcases bc.eq_or_lt with rfl|bc
    · rw [rotate,repeated]
      exact T.zero_mem
    exact step _ _ _ ab bc
  rcases le_total i j with h|h
  · rcases le_total j l with g|g
    · exact weak i j l h g
    rcases le_total l i with f|f
    · rw [rotate,rotate]
      exact weak l i j f h
    · rw [rotate,reverse_first,rotate,rotate]
      exact T.neg_mem (weak i l j f g)
  · rcases le_total i l with g|g
    · rw [reverse_first]
      exact T.neg_mem (weak j i l h g)
    rcases le_total j l with f|f
    · rw [rotate]
      exact weak j l i f g
    · rw [reverse_first,rotate,rotate]
      exact T.neg_mem (weak l j i f h)

theorem pure_mem {k : Type u} [Field k] [Algebra k R]
    (T : Submodule k R) (x : Fin 3 → Fin 4 → R) (h : ∀ d, minors x d ∈ T)
    (i j l : Fin 4) : volume (atD x i) (atD x j) (atD x l) ∈ T := by
  refine sorted_three T (atD x) ?_ i j l
  intro a b c ab bc
  have cases' : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
      (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) := by omega
  rcases cases' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have eq : volume (atD x 0) (atD x 1) (atD x 2) = -minors x 3 := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,cof,wedge,nextRow,lastRow] <;> ring
    rw [eq]
    exact T.neg_mem (h 3)
  · have eq : volume (atD x 0) (atD x 1) (atD x 3) = minors x 2 := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,cof,wedge,nextRow,lastRow] <;> ring
    rw [eq]
    exact h 2
  · have eq : volume (atD x 0) (atD x 2) (atD x 3) = -minors x 1 := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,dual1,cof,wedge,nextRow,lastRow] <;> ring
    rw [eq]
    exact T.neg_mem (h 1)
  · have eq : volume (atD x 1) (atD x 2) (atD x 3) = minors x 0 := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,dual0,cof,wedge,nextRow,lastRow] <;> ring
    rw [eq]
    exact h 0

variable {k : Type u} [Field k] [Algebra k R]

noncomputable def scaled (V : Submodule k R) (w : R) := V.map (LinearMap.mulLeft k (w^2))

theorem double_axis {V : Submodule k R} (w : R) (i j : Fin 3) (p : ThreeVector R)
    (hp : ∀ t, p t ∈ V) : volume (atP w i) (atP w j) p ∈ scaled V w := by
  rw [first_axis,area]
  unfold atP
  split <;> split
  · exact ⟨_,V.sub_mem (hp (lastRow i)) (hp (nextRow i)),
      show w^2*(p (lastRow i)-p (nextRow i)) = _ by ring⟩
  · exact ⟨_,hp (lastRow i),show w^2*p (lastRow i) = _ by ring⟩
  · exact ⟨_,V.neg_mem (hp (nextRow i)),show w^2*(-p (nextRow i)) = _ by ring⟩
  · exact ⟨0,V.zero_mem,show w^2*0 = _ by ring⟩

end Readings

namespace Recovered
open Readings
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [Algebra k R] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} {f : Frame ρ}
    {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
    {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R} (h : Recovered f V L w x a z)
include h

theorem one_axis (i : Fin 3) (b c : Fin 4) :
    volume (atP w i) (atD x b) (atD x c) ∈ scaled V w := by
  rw [first_axis,area_D]
  have eq : cof x i = fun j => w * a i j := funext (h.wedge_entries i)
  have read : matrix (cof x i) b c = w*matrix (a i) b c := by
    rw [eq]
    fin_cases b <;> fin_cases c <;> simp [matrix]
  rw [read]
  exact ⟨_,(matrix_mem (h.quadratic i) b c).1,show w^2*matrix (a i) b c = _ by ring⟩

theorem column_minor (i j l : Fin 7) :
    volume (columns w x i) (columns w x j) (columns w x l) ∈ scaled V w := by
  have p (s t : Fin 3) : atP w s t ∈ V := by
    unfold atP
    split
    · exact h.constant
    · exact V.zero_mem
  have r (s t) : atD x s t ∈ V := (h.tangent t s).1
  have m (d) : minors x d ∈ scaled V w := ⟨_,(h.cubic d).1,(h.triple_entries d).symm⟩
  refine Fin.addCases (m := 3) (n := 4) (fun b => ?_) (fun b => ?_) i <;>
    refine Fin.addCases (m := 3) (n := 4) (fun c => ?_) (fun c => ?_) j <;>
      refine Fin.addCases (m := 3) (n := 4) (fun d => ?_) (fun d => ?_) l <;>
        simp only [columns_left,columns_right]
  · exact double_axis w b c _ (p d)
  · exact double_axis w b c _ (r d)
  · rw [rotate,rotate]
    exact double_axis w d b _ (r c)
  · exact h.one_axis b c d
  · rw [rotate]
    exact double_axis w c d _ (r b)
  · rw [rotate]
    exact h.one_axis c d b
  · rw [rotate,rotate]
    exact h.one_axis d b c
  · exact pure_mem _ x m b c d

theorem ordered_minor (q : GenusTwelve.Column) :
    AlgebraicGeometry.Grassmannian.plucker (Net.graph w x) q ∈ scaled V w := by
  rw [← GenusTwelve.minorAt_column,literal]
  exact h.column_minor _ _ _

end Recovered
end FanoThreefolds.PanelE.GenusTwelveRecognition
