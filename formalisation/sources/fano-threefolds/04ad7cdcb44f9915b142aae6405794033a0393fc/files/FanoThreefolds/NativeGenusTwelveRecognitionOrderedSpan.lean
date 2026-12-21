import FanoThreefolds.NativeGenusTwelveRecognitionMixedSpan
import FanoThreefolds.NativeGenusTwelveRecognitionMobile
import FanoThreefolds.NativeGenusTwelveRecognitionMaximalMinors

/-! All two hundred and ten ordered Plücker entries span the original
fourteen-dimensional space after multiplication by the fixed square. -/

open AlgebraicGeometry Module
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open Readings Exterior
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ}
  {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
  {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R}

namespace Readings

noncomputable def orderedSpan (k : Type u) [Field k] [Algebra k R]
    (w : R) (x : Fin 3 → Fin 4 → R) : Submodule k R :=
  Submodule.span k (Set.range fun q : GenusTwelve.Column =>
    Grassmannian.plucker (Net.graph w x) q)

theorem volume_mem (k : Type u) [Field k] [Algebra k R]
    (w : R) (x : Fin 3 → Fin 4 → R) (i j l : Fin 7) :
    volume (columns w x i) (columns w x j) (columns w x l) ∈ orderedSpan k w x := by
  by_cases ij : i = j
  · rw [ij,repeated]
    exact Submodule.zero_mem _
  by_cases jl : j = l
  · rw [jl,rotate,repeated]
    exact Submodule.zero_mem _
  by_cases il : i = l
  · rw [il,rotate,rotate,repeated]
    exact Submodule.zero_mem _
  let q : GenusTwelve.Column := ⟨![i,j,l],by
    intro b c e
    fin_cases b <;> fin_cases c <;> simp [ij,jl,il,Ne.symm ij,Ne.symm jl,Ne.symm il] at e ⊢⟩
  apply Submodule.subset_span
  exact ⟨q,(GenusTwelve.minorAt_column _ q).symm.trans (literal w x i j l)⟩

theorem double_read (w : R) (p : ThreeVector R) (i : Fin 3) :
    volume (atP w (nextRow i)) (atP w (lastRow i)) p = w^2*p i := by
  fin_cases i <;> simp [first_axis,area,atP,nextRow,lastRow] <;> ring

theorem mixed_read (k : Type u) [Field k] [Algebra k R]
    (w : R) (x : Fin 3 → Fin 4 → R) (i : Fin 3) (b : Fin 7) :
    w^2*columns w x b i ∈ orderedSpan k w x := by
  have t := volume_mem k w x (Fin.castAdd 4 (nextRow i)) (Fin.castAdd 4 (lastRow i)) b
  rw [columns_left,columns_left,double_read] at t
  exact t

theorem triple_read (k : Type u) [Field k] [Algebra k R]
    (w : R) (x : Fin 3 → Fin 4 → R) (i : Fin 4) :
    minors x i ∈ orderedSpan k w x := by
  have t (b c d : Fin 4) : volume (atD x b) (atD x c) (atD x d) ∈ orderedSpan k w x := by
    simpa only [columns_right] using
      volume_mem k w x (Fin.natAdd 3 b) (Fin.natAdd 3 c) (Fin.natAdd 3 d)
  fin_cases i
  · have eq : minors x 0 = volume (atD x 1) (atD x 2) (atD x 3) := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,dual0,cof,wedge,nextRow,lastRow] <;> ring
    change minors x 0 ∈ orderedSpan k w x
    rw [eq]
    exact t 1 2 3
  · have eq : minors x 1 = -volume (atD x 0) (atD x 2) (atD x 3) := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,dual1,cof,wedge,nextRow,lastRow] <;> ring
    change minors x 1 ∈ orderedSpan k w x
    rw [eq]
    exact (orderedSpan k w x).neg_mem (t 0 2 3)
  · have eq : minors x 2 = volume (atD x 0) (atD x 1) (atD x 3) := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,cof,wedge,nextRow,lastRow] <;> ring
    change minors x 2 ∈ orderedSpan k w x
    rw [eq]
    exact t 0 1 3
  · have eq : minors x 3 = -volume (atD x 0) (atD x 1) (atD x 2) := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,cof,wedge,nextRow,lastRow] <;> ring
    change minors x 3 ∈ orderedSpan k w x
    rw [eq]
    exact (orderedSpan k w x).neg_mem (t 0 1 2)

end Readings

variable [CharZero k] [IsAlgClosed k] [IsDomain R]

theorem Recovered.ordered_span (h : Recovered f V L w x a z)
    (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L) :
    orderedSpan k w x = scaled V w := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.map_le_iff_le_comap.mpr ?_)
  · rintro _ ⟨q,rfl⟩
    exact h.ordered_minor q
  refine h.generates o lin _ ?_ ?_ ?_ ?_
  · change w^2*w ∈ orderedSpan k w x
    simpa only [columns_left,atP,if_true] using mixed_read k w x 0 (Fin.castAdd 4 0)
  · intro i j
    change w^2*x i j ∈ orderedSpan k w x
    simpa only [columns_right,atD] using mixed_read k w x i (Fin.natAdd 3 j)
  · intro i b c
    change w^2*matrix (a i) b c ∈ orderedSpan k w x
    have t := volume_mem k w x (Fin.castAdd 4 i) (Fin.natAdd 3 b) (Fin.natAdd 3 c)
    rw [columns_left,columns_right,columns_right,first_axis,area_D] at t
    have eq : cof x i = fun j => w * a i j := funext (h.wedge_entries i)
    have read : matrix (cof x i) b c = w*matrix (a i) b c := by
      rw [eq]
      fin_cases b <;> fin_cases c <;> simp [matrix]
    rw [read,← mul_assoc,← pow_two] at t
    exact t
  · intro i
    change w^2*z i ∈ orderedSpan k w x
    rw [← h.triple_entries]
    exact triple_read k w x i

theorem Frame.reconstruct (f : Frame ρ) (o : Orders V ρ) :
    ∃ (B : GenusTwelve.Net k) (w : R) (x : Fin 3 → Fin 4 → R),
      LinearIndependent k B ∧ GenusTwelve.Admissible B ∧ w ≠ 0 ∧
      orderedSpan k w x = scaled V w ∧
      ∀ t c, GenusTwelve.contractedMinor ((B t).map (algebraMap k R)) (Net.graph w x) c = 0 := by
  obtain ⟨L,lin,w,x,a,z,h⟩ := f.recovered_of_mobile o (f.mobile o)
  obtain ⟨B,ind,good,test⟩ := h.admissible_net o lin
  exact ⟨B,w,x,ind,good,h.nonzero,h.ordered_span o lin,test⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition
