import FanoThreefolds.NativeGenusTenRecognitionPencilRows
import FanoThreefolds.NativeGenusTenRecognitionChain

/-! A basis in which the signed minors are precisely the three Hankel quadrics. -/

open Module Matrix
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open Sym

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {V : Submodule k R} {J : Jets V} {P : Pencil J}

structure Hankel (P : Pencil J) where
  B : Blocks P
  p : Four R
  w : Vec R
  span_p : Submodule.span k (Set.range p) = B.directions
  span_w : Submodule.span k (Set.range w) = Submodule.span k (Set.range B.entries)
  cw : B.r * w 0 = p 0 * p 2 - p 1 * p 1
  dw : B.r * w 1 = p 0 * p 3 - p 1 * p 2
  bw : B.r * w 2 = p 1 * p 3 - p 2 * p 2

namespace Blocks

set_option maxHeartbeats 520000 in
private theorem independent_brackets {x y z : Vec k} (ind : LinearIndependent k ![x,y,z]) :
    LinearIndependent k ![brackets x y,brackets x z,brackets y z] := by
  let M : Three k := Matrix.of ![x,y,z]
  let N : Three k := Matrix.of ![brackets x y,brackets x z,brackets y z]
  have u : IsUnit M := (Matrix.linearIndependent_row_iff_isUnit (A := M)).mp ind
  have eq : N.det = M.det^2 := by
    simp [N,M,Matrix.det_fin_three,brackets]
    ring
  have unit : IsUnit N := N.isUnit_iff_isUnit_det.mpr (eq.symm ▸
    (M.isUnit_iff_isUnit_det.mp u).pow 2)
  exact (Matrix.linearIndependent_row_iff_isUnit (A := N)).mpr unit

private theorem recover_span (v : Vec R) {x y z : Vec k}
    (ind : LinearIndependent k ![x,y,z]) :
    let f := Fintype.linearCombination k v
    Submodule.span k (Set.range ![f x, f y, f z]) = Submodule.span k (Set.range v) := by
  intro f
  have all : Submodule.span k (Set.range ![x,y,z]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card ind]
    simp [Vec]
  have eq : ![f x,f y,f z] = f ∘ ![x,y,z] := by funext i; fin_cases i <;> rfl
  rw [eq,Set.range_comp,← Submodule.map_span,all,Submodule.map_top]
  exact Fintype.range_linearCombination _ _

variable (B : Blocks P)

private noncomputable def rowMap (v : Vec R) (hv : ∀ i, v i ∈ B.directions) :
    Vec k →ₗ[k] B.directions :=
  (Fintype.linearCombination k v).codRestrict B.directions (linear_mem B.directions hv)

noncomputable def upperRow := B.rowMap B.top B.top_direction
noncomputable def lowerRow := B.rowMap B.bottom B.bottom_direction

theorem hankel [IsAlgClosed k] [IsDomain R] (pr : Primitive V) :
    ∃ H : Hankel P, H.B = B := by
  letI := J.finiteU
  letI : Module.Finite k B.directions := Module.Finite.of_injective
    (Submodule.inclusion B.direction_mem) (Submodule.inclusion_injective B.direction_mem)
  have reg (a) (nz : a ≠ 0) : LinearIndependent k ![B.upperRow a,B.lowerRow a] := by
    apply LinearIndependent.of_comp B.directions.subtype
    have eq : B.directions.subtype ∘ ![B.upperRow a,B.lowerRow a] =
        ![Fintype.linearCombination k B.top a,Fintype.linearCombination k B.bottom a] := by
      funext i; fin_cases i <;> rfl
    rw [eq]
    exact B.regular pr a nz
  obtain ⟨x,y,z,h,g,ind,ip⟩ := Chain.exists_chain B.upperRow B.lowerRow reg B.direction_bound
  let T := Fintype.linearCombination k B.top
  let L := Fintype.linearCombination k B.bottom
  let f := Fintype.linearCombination k B.entries
  let p : Four R := ![T x,T y,T z,L z]
  let w : Vec R := ![f (brackets x y),f (brackets x z),f (brackets y z)]
  have hx : L x = T y := congrArg Subtype.val h
  have hy : L y = T z := congrArg Subtype.val g
  have sp : Submodule.span k (Set.range p) = B.directions := by
    have ee : p = B.directions.subtype ∘
        ![B.upperRow x,B.upperRow y,B.upperRow z,B.lowerRow z] := by
      funext i; fin_cases i <;> rfl
    have full : Submodule.span k (Set.range
        ![B.upperRow x,B.upperRow y,B.upperRow z,B.lowerRow z]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      rw [finrank_span_eq_card ip,Fintype.card_fin]
      exact B.direction_bound
    rw [ee,Set.range_comp,← Submodule.map_span,full,Submodule.map_top,Submodule.range_subtype]
  have sw : Submodule.span k (Set.range w) =
      Submodule.span k (Set.range B.entries) := recover_span B.entries (independent_brackets ind)
  have r (u v) : B.r * f (brackets u v) = T u * L v - L u * T v := B.determinant pr u v
  refine ⟨⟨B,p,w,sp,sw,?_,?_,?_⟩,rfl⟩
  · exact (r x y).trans (by rw [hx,hy] <;> rfl)
  · exact (r x z).trans (by rw [hx] <;> rfl)
  exact (r y z).trans (by rw [hy] <;> rfl)

end Blocks

namespace Hankel

variable (H : Hankel P)

theorem pm (i : Fin 4) : H.p i ∈ H.B.directions := by
  rw [← H.span_p]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem pU (i : Fin 4) : H.p i ∈ J.U := H.B.direction_mem (H.pm i)

theorem wU (i : Fin 3) : H.w i ∈ J.U := by
  have inc : Submodule.span k (Set.range H.B.entries) ≤ J.U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact H.B.entryU j
  apply inc
  rw [← H.span_w]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem rep {x} (h : x ∈ H.B.directions) : ∃ a : Four k, Fintype.linearCombination k H.p a = x :=
  (Submodule.mem_span_range_iff_exists_fun k).mp (H.span_p.ge h)

end Hankel
end FanoThreefolds.PanelE.GenusTenRecognition
