import FanoThreefolds.NativeGenusSixRecognitionJetBasis

open Module MvPolynomial
open scoped Pointwise

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition.JetBasis

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]
    {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ}
    {x : Fin 3 → R} {y : Fin 4 → R} (S : JetBasis V f x y)
include S

/-- The order-four space is identified with actual homogeneous quadrics
in the four double-point sections. -/
theorem unique_quadratic {w : R} (hw : w ∈ orderSpace V ρ 2 * orderSpace V ρ 2) :
    ∃! Q : homogeneousSubmodule (Fin 4) k 2, w = aeval y Q.val := by
  let H := homogeneousSubmodule (Fin 4) k 2
  let ev := (aeval (R := k) y).toLinearMap.domRestrict H
  have ran : LinearMap.range ev = orderSpace V ρ 2 * orderSpace V ρ 2 := by
    unfold ev H
    rw [LinearMap.range_domRestrict,eval_power,S.span,pow_two]
  have rank : finrank k H = 10 := by
    unfold H
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  letI : FiniteDimensional k H := Module.finite_of_finrank_pos (by rw [rank]; decide)
  have h := ev.finrank_range_add_finrank_ker
  rw [ran,S.square_rank,rank] at h
  have inj := LinearMap.ker_eq_bot.mp
    (show LinearMap.ker ev = ⊥ from Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨Q,hQ⟩ := ran.ge hw
  refine ⟨Q,hQ.symm,?_⟩
  intro T hT
  exact inj (hT.symm.trans hQ.symm)

theorem mixed_member {ι : Type*} [Fintype ι] (A : ι → Forms k 1)
    (Y : ι → R) (mem : ∀ i, Y i ∈ orderSpace V ρ 2)
    (syzygy : ∑ i, (A i).val * f.lead 2 (Y i) = 0) :
    ∑ i, aeval x (A i).val * Y i ∈ orderSpace V ρ 2 * orderSpace V ρ 2 := by
  have h : (∑ i, aeval x (A i).val * Y i) ∈ orderSpace (V*V) ρ (1+2) :=
    Submodule.sum_mem _ (fun i _ => order_mul (S.linear_read (A i)).1 (mem i))
  have vanish : f.lead (1+2) (∑ i, aeval x (A i).val * Y i) = 0 := by
    rw [map_sum]
    refine Eq.trans ?_ syzygy
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [f.lead_mul (S.linear_read (A i)).1.2 (mem i).2,(S.linear_read (A i)).2]
  rw [S.double_square]
  exact ⟨h.1,(f.lead_eq_zero_iff h.2).mp vanish⟩

/-- For any linear syzygy of the leading quadrics, the error in the
original chart is a unique homogeneous quadratic in the doubles. -/
theorem lift_syzygy {ι : Type*} [Fintype ι] (A : ι → Forms k 1)
    (Y : ι → R) (mem : ∀ i, Y i ∈ orderSpace V ρ 2)
    (syzygy : ∑ i, (A i).val * f.lead 2 (Y i) = 0) :
    ∃! Q : homogeneousSubmodule (Fin 4) k 2,
      ∑ i, aeval x (A i).val * Y i = aeval y Q.val :=
  S.unique_quadratic (S.mixed_member A Y mem syzygy)

set_option maxHeartbeats 450000 in
/-- With t = y 0 and Yᵢ = y i.succ, all quadratic terms except t²
have a factor among the three Yᵢ. -/
theorem split_square {w : R} (hw : w ∈ orderSpace V ρ 2 * orderSpace V ρ 2) :
    ∃ (c : k) (B : Fin 3 → R), (∀ i, B i ∈ orderSpace V ρ 2) ∧
      w = c • (y 0)^2 + ∑ i, B i * y i.succ := by
  let U := orderSpace V ρ 2
  have expansion {a : R} (ha : a ∈ U) :
      ∃ u : Fin 4 → k, u 0 • y 0 + ∑ i : Fin 3, u i.succ • y i.succ = a := by
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (S.span.ge ha)
    exact ⟨u,(Fin.sum_univ_succ (fun i : Fin 4 => u i • y i)).symm.trans hu⟩
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro a ha b hb
    obtain ⟨u,eu⟩ := expansion ha
    obtain ⟨v,ev⟩ := expansion hb
    refine ⟨u 0 * v 0,fun i => u i.succ • b + u 0 • (v i.succ • y 0),?_,?_⟩
    · exact fun i => U.add_mem (U.smul_mem _ hb) (U.smul_mem _ (U.smul_mem _ (S.doubles 0)))
    have front : (u 0 • y 0) * b = (u 0 * v 0) • (y 0)^2 +
        ∑ i : Fin 3, (u 0 • (v i.succ • y 0)) * y i.succ := by
      rw [← ev,mul_add,Finset.mul_sum]
      congr 1
      · rw [smul_mul_assoc,mul_smul_comm,smul_smul,pow_two]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
    have tail : (∑ i : Fin 3, u i.succ • y i.succ) * b =
        ∑ i : Fin 3, (u i.succ • b) * y i.succ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc,smul_mul_assoc,mul_comm (y i.succ)]
    rw [← eu,add_mul,front,tail]
    simp only [add_mul,Finset.sum_add_distrib]
    abel
  · rintro a b ⟨c,A,hA,ea⟩ ⟨d,B,hB,eb⟩
    refine ⟨c+d,fun i => A i + B i,fun i => U.add_mem (hA i) (hB i),?_⟩
    simp only [ea,eb,add_smul,add_mul,Finset.sum_add_distrib]
    abel

/-- Change a row by double sections without changing its first jets.
The lifted identity then has only a scalar multiple of t² on the right. -/
theorem lift_row (A : Fin 3 → Forms k 1)
    (syzygy : ∑ i : Fin 3, (A i).val * f.lead 2 (y i.succ) = 0) :
    ∃ (U : Fin 3 → R) (c : k),
      (∀ i, U i ∈ orderSpace V ρ 1) ∧ (∀ i, f.lead 1 (U i) = (A i).val) ∧
      (∀ i, aeval x (A i).val - U i ∈ orderSpace V ρ 2) ∧
      ∑ i, U i * y i.succ = c • (y 0)^2 := by
  obtain ⟨c,B,mem,eq⟩ := S.split_square
    (S.mixed_member A (fun i => y i.succ) (fun i => S.doubles i.succ) syzygy)
  refine ⟨fun i => aeval x (A i).val - B i,c,?_,?_,?_,?_⟩
  · intro i
    exact (orderSpace V ρ 1).sub_mem (S.linear_read (A i)).1
      (orderSpace_anti V ρ (by decide : 1 ≤ 2) (mem i))
  · intro i
    rw [map_sub,(S.linear_read (A i)).2,f.lead_high 1 (mem i).2,sub_zero]
  · intro i
    rw [sub_sub_cancel]
    exact mem i
  · simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_iff_eq_add.mpr eq

end FanoThreefolds.PanelE.GenusSixRecognition.JetBasis
