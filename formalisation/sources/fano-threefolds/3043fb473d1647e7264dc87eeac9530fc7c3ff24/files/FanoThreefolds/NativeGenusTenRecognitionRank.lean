import FanoThreefolds.NativeGenusTenRecognitionSpan

/-! The fourteen reconstructed coordinates span the complete linear system.
After its order-two subsystem, three independent readings come from one
column of the symmetric matrix. The final corner cannot lie in their span. -/

open Module MvPolynomial
universe u v

namespace FanoThreefolds.PanelE.GenusTenRecognition

open Sym Rows
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {J : Jets V} {P : Pencil J} {H : Hankel P}

theorem Jets.square_closed {a b : R} (ha : a ∈ V) (hb : b ∈ J.U)
    (h : a*a - b*a ∈ J.U * J.U) : a ∈ J.U := by
  have h0 : J.readVV (a*a - b*a) = 0 := by
    refine Jets.read_zero (fun x hx y hy => ?_) h
    rw [J.mulVV (J.UV hx) (J.UV hy),J.zero0 (J.UT hx),zero_mul]
  rw [map_sub,J.mulVV ha ha,J.mulVV (J.UV hb) ha,J.zero0 (J.UT hb),zero_mul,sub_zero] at h0
  have t := (J.ker0 ha).mp (or_self_iff.mp (mul_eq_zero.mp h0))
  have h1 : J.readTT (a*a - b*a) = 0 := by
    refine Jets.read_zero (fun x hx y hy => ?_) h
    rw [J.mulTT (J.UT hx) (J.UT hy),J.zero1 hx,zero_mul]
  rw [map_sub,J.mulTT t t,J.mulTT (J.UT hb) t,J.zero1 hb,zero_mul,sub_zero] at h1
  exact (J.ker1 t).mp (or_self_iff.mp (mul_eq_zero.mp h1))

namespace Recovery

variable (D : Recovery H)

/-- Inside the recovered system, keep sections whose product with r
can be written as b A plus products in the original eight-space. -/
noncomputable def middle : Submodule k R :=
  D.system ⊓ (J.U.map (LinearMap.mulRight k D.A) ⊔ J.U * J.U).comap
    (LinearMap.mulLeft k H.B.r)

theorem in_middle : J.U ≤ D.middle := by
  intro x hx
  exact ⟨D.contains_U hx,Submodule.mem_sup_right (Submodule.mul_mem_mul H.B.rm hx)⟩

theorem diag_middle : D.A ∈ D.middle :=
  ⟨D.coordinate 13,Submodule.mem_sup_left ⟨H.B.r,H.B.rm,rfl⟩⟩

theorem row_middle (i : Fin 4) : D.q i ∈ D.middle := by
  refine ⟨D.q_mem i,Submodule.mem_sup.mpr
    ⟨H.p i * D.A,⟨H.p i,H.pU i,rfl⟩,-step H.w H.p i,Submodule.neg_mem _ (H.step_mem i),?_⟩⟩
  change H.p i * D.A + -step H.w H.p i = H.B.r * D.q i
  rw [D.row i,mul_comm (H.p i),sub_eq_add_neg]

theorem strict [IsDomain R] : D.middle < D.system := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro eq
  have hx : D.x ∈ D.middle := eq.symm ▸ (show D.x ∈ D.system from D.coordinate 0)
  have mem : H.B.r * D.x ∈ J.U.map (LinearMap.mulRight k D.A) ⊔ J.U * J.U := hx.2
  obtain ⟨_,⟨b,hb,rfl⟩,c,hc,h⟩ := Submodule.mem_sup.mp mem
  change b * D.A + c = H.B.r * D.x at h
  rw [D.corner] at h
  apply D.diagonal_out
  apply Jets.square_closed D.am (J.U.sub_mem (H.wU 1) hb)
  have e : D.A * D.A - (H.w 1 - b) * D.A = -c - H.w 2 * H.w 0 := by
    linear_combination h
  rw [e]
  exact Submodule.sub_mem _ (Submodule.neg_mem _ hc)
    (Submodule.mul_mem_mul (H.wU 2) (H.wU 0))

private theorem three_forms {z : PlaneRing k} (nz : z ≠ 0)
    (S : Submodule k (PlaneRing k)) [Module.Finite k S]
    (u : basisSquare k 2 * z ∈ S) (v : basisSquare k 4 * z ∈ S)
    (r : basisSquare k 5 * z ∈ S) : 3 ≤ finrank k S := by
  let p : Fin 3 → Fin 6 := ![2,4,5]
  have ip : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have ind : LinearIndependent k (basisSquare k) :=
    Fintype.linearIndependent_iff.mpr fun a h i => congrFun (Sym.sq_independent a h) i
  let g := LinearMap.mulRight k z
  have ig : Function.Injective g := fun _ _ e => mul_right_cancel₀ nz e
  have q := (ind.comp p ip).map' g (LinearMap.ker_eq_bot.mpr ig)
  have lo : Submodule.span k (Set.range (g ∘ basisSquare k ∘ p)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact u
    · exact v
    exact r
  have b := Submodule.finrank_mono lo
  rw [finrank_span_eq_card q,Fintype.card_fin] at b
  exact b

theorem middle_bound [IsDomain R] : 11 ≤ finrank k D.middle := by
  letI := J.finiteV
  let le : D.middle ≤ V := inf_le_left.trans D.system_le
  letI : Module.Finite k D.middle :=
    Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  obtain ⟨f,z,nz,ev,van⟩ := Jets.leading_product D.am D.diagonal_out
  let g := (f.comp (LinearMap.mulLeft k H.B.r)).comp D.middle.subtype
  let I := Submodule.inclusion D.in_middle
  have ker : LinearMap.range I ≤ LinearMap.ker g := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (van _ (Submodule.mul_mem_mul H.B.rm x.property))
  have rankI : finrank k (LinearMap.range I) = 8 :=
    (LinearMap.finrank_range_of_inj (Submodule.inclusion_injective D.in_middle)).trans J.rankU
  have km := rankI.ge.trans (Submodule.finrank_mono ker)
  let L := (LinearMap.mulRight k z).comp J.r2
  have cover : H.B.directions ≤ (LinearMap.range g).comap L := by
    rw [← H.span_p]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨D.q i,D.row_middle i⟩,?_⟩
    change f (H.B.r * D.q i) = J.r2 (H.p i) * z
    rw [D.row i,mul_comm D.A,map_sub,ev _ (H.pU i),van _ (H.step_mem i),sub_zero]
  have hu : J.r2 (H.B.F.y 2) * z ∈ LinearMap.range g := cover H.B.direction_u
  have hv : J.r2 (H.B.F.y 4) * z ∈ LinearMap.range g := cover H.B.direction_v
  have hr : J.r2 H.B.r * z ∈ LinearMap.range g :=
    ⟨⟨D.A,D.diag_middle⟩,ev _ H.B.rm⟩
  rw [H.B.F.read_y] at hu hv
  rw [H.B.r_read] at hr
  have rm := three_forms nz (LinearMap.range g) hu hv hr
  have rank := g.finrank_range_add_finrank_ker
  omega

theorem spans [IsDomain R] : D.system = V := by
  letI := J.finiteV
  letI : Module.Finite k D.system := Module.Finite.of_injective
    (Submodule.inclusion D.system_le) (Submodule.inclusion_injective D.system_le)
  apply Submodule.eq_of_le_of_finrank_le D.system_le
  rw [J.rankV]
  exact lt_of_le_of_lt D.middle_bound (Submodule.finrank_lt_finrank_of_lt D.strict)

end Recovery

/-- The reconstruction in the domain of section values over the original field. -/
theorem reconstruct [CharZero k] [IsAlgClosed k] [IsDomain R]
    (pr : Primitive V) (jet : Nonempty (Jets V)) :
    ∃ h : Fin 14 → R, Submodule.span k (Set.range h) = V ∧
      ∀ i, GenusTen.Adjoint.values h i = 0 := by
  obtain ⟨J⟩ := jet
  obtain ⟨K,Q,⟨B⟩⟩ := blocks J pr
  obtain ⟨G,_⟩ := B.hankel pr
  obtain ⟨D⟩ := G.recover pr
  exact ⟨D.tuple,D.spans,D.vanish⟩

end FanoThreefolds.PanelE.GenusTenRecognition
