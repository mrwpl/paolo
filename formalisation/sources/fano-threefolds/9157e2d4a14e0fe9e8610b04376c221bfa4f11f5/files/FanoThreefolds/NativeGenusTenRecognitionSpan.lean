import FanoThreefolds.NativeGenusTenRecognitionPfaffians

/-! Span of the initial eight coordinates and the nonzero first or zeroth
reading of the recovered diagonal. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open Sym Rows

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {V : Submodule k R} {J : Jets V} {P : Pencil J} {H : Hankel P}

namespace Jets

theorem read_zero {f : R →ₗ[k] PlaneRing k}
    (van : ∀ x ∈ J.U, ∀ y ∈ J.U, f (x*y) = 0)
    {z} (hz : z ∈ J.U * J.U) : f z = 0 := by
  refine Submodule.mul_induction_on (C := fun w => f w = 0) hz van ?_
  intro u v a b
  rw [map_add,a,b,zero_add]

theorem van0 {z} (hz : z ∈ J.U * J.U) : J.read0 z = 0 := by
  refine read_zero (fun x hx y hy => ?_) hz
  rw [J.mul0 hx (J.UV hy),J.zero0 (J.UT hy),mul_zero]

theorem van1 {z} (hz : z ∈ J.U * J.U) : J.read1 z = 0 := by
  refine read_zero (fun x hx y hy => ?_) hz
  rw [J.mul1 hx (J.UT hy),J.zero1 hy,mul_zero]

theorem reduced {b a : R} (hb : b ∈ J.U) (nb : J.r2 b ≠ 0) (ha : a ∈ V)
    (prod : b*a ∈ J.U * J.U) : a ∈ J.U := by
  have h := J.van0 prod
  rw [J.mul0 hb ha] at h
  have t := (J.ker0 ha).mp ((mul_eq_zero.mp h).resolve_left nb)
  have g := J.van1 prod
  rw [J.mul1 hb t] at g
  exact (J.ker1 t).mp ((mul_eq_zero.mp g).resolve_left nb)

theorem leading_product {a} (ha : a ∈ V) (nz : a ∉ J.U) :
    ∃ (f : R →ₗ[k] PlaneRing k) (v : PlaneRing k), v ≠ 0 ∧
      (∀ x ∈ J.U, f (x*a) = J.r2 x * v) ∧ ∀ x ∈ J.U * J.U, f x = 0 := by
  by_cases t : a ∈ J.T
  · exact ⟨J.read1,J.r1 a,(J.ker1 t).not.mpr nz,fun _ h => J.mul1 h t,fun _ h => J.van1 h⟩
  exact ⟨J.read0,J.r0 a,(J.ker0 ha).not.mpr t,fun _ h => J.mul0 h ha,fun _ h => J.van0 h⟩

end Jets

namespace Recovery
variable (D : Recovery H)

noncomputable def system : Submodule k R := Submodule.span k (Set.range D.tuple)

theorem system_le : D.system ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact D.tuple_mem i

theorem coordinate (i : Fin 14) : D.tuple i ∈ D.system := Submodule.subset_span ⟨i,rfl⟩

theorem p_mem (i : Fin 4) : H.p i ∈ D.system := by
  fin_cases i
  · exact D.coordinate 4
  · exact D.system.neg_mem_iff.mp (D.coordinate 6)
  · exact D.system.neg_mem_iff.mp (D.coordinate 10)
  exact D.system.neg_mem_iff.mp (D.coordinate 3)

theorem q_mem (i : Fin 4) : D.q i ∈ D.system := by
  fin_cases i
  · exact D.coordinate 5
  · exact D.coordinate 7
  · exact D.system.neg_mem_iff.mp (D.coordinate 9)
  exact D.coordinate 1

theorem w_mem (i : Fin 3) : H.w i ∈ D.system := by
  fin_cases i
  · exact D.coordinate 11
  · have m : H.w 1 - D.A ∈ D.system := D.coordinate 12
    exact (D.system.sub_mem_iff_left (show D.A ∈ D.system from D.coordinate 13)).mp m
  exact D.coordinate 8

theorem contains_U : J.U ≤ D.system := by
  have d : H.B.directions ≤ D.system := by
    rw [← H.span_p]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact D.p_mem i
  have w : Submodule.span k (Set.range H.B.entries) ≤ D.system := by
    rw [← H.span_w]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact D.w_mem i
  have ew (i) := w (Submodule.subset_span (Set.mem_range_self i))
  refine H.B.F.span.trans (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ew 0
    · exact ew 1
    · exact d H.B.direction_u
    · exact ew 2
    · exact d H.B.direction_v
    exact D.coordinate 2
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | h
  · exact d (H.B.third_sub P.st)
  rw [Set.mem_singleton_iff.mp h]
  exact d (H.B.third_sub P.tt)

private theorem equator (H : Hankel P) (i : Fin 4) :
    aeval ![(1:k),0,0] (J.r2 (H.p i)) = 0 := by
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp (H.pm i)
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  have z : J.r2 y = 0 := hy.2
  rw [← eq]
  simp [map_add,map_smul,z,H.B.F.read_y,Sym.sq,aeval_X]

theorem diagonal_out [IsDomain R] : D.A ∉ J.U := by
  intro a
  have q (i : Fin 4) : D.q i ∈ J.U := by
    apply Jets.reduced H.B.rm H.leading.nr (D.qm i)
    rw [D.row i]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul a (H.pU i)) (H.step_mem i)
  let ρ := (aeval ![(1:k),0,0]).toLinearMap.comp J.r2
  have z (i j : Fin 4) : exterior (ρ ∘ H.w) i j = 0 := by
    have e := congrArg J.read2 (H.minors.q_wedge D.row i j)
    rw [H.exterior_read,map_sub,J.mul2 (H.pU j) (q i),J.mul2 (H.pU i) (q j)] at e
    have h := congrArg (aeval ![(1:k),0,0]) e
    simp only [map_sub,map_mul,equator H,zero_mul,sub_zero] at h
    fin_cases i <;> fin_cases j <;> simpa [exterior,ρ] using h
  have a0 : ρ (H.w 0) = 0 := by
    have h : ρ (H.w 0) * ρ (H.w 0) = 0 := z 0 1
    exact or_self_iff.mp (mul_eq_zero.mp h)
  have a2 : ρ (H.w 2) = 0 := by
    have h : ρ (H.w 2) * ρ (H.w 2) = 0 := z 2 3
    exact or_self_iff.mp (mul_eq_zero.mp h)
  have a1 : ρ (H.w 1) = 0 := by
    have h : ρ (H.w 1) * ρ (H.w 1) - ρ (H.w 2) * ρ (H.w 0) = 0 := z 0 3
    rw [a0,mul_zero,sub_zero] at h
    exact or_self_iff.mp (mul_eq_zero.mp h)
  have le : Submodule.span k (Set.range H.w) ≤ LinearMap.ker ρ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases i <;> assumption
  have mem : H.B.entries 0 ∈ Submodule.span k (Set.range H.B.entries) :=
    Submodule.subset_span ⟨0,rfl⟩
  have h : ρ (H.B.F.y 0) = 0 := LinearMap.mem_ker.mp (le (H.span_w.ge mem))
  change aeval ![(1:k),0,0] (J.r2 (H.B.F.y 0)) = 0 at h
  simp [H.B.F.read_y,Sym.sq,aeval_X] at h

end Recovery
end FanoThreefolds.PanelE.GenusTenRecognition
