import FanoThreefolds.NativeGenusSevenRecognitionDoubleRank

/-! A linear correction to a skew presentation is obtained by lifting one
cubic relation and eliminating a variable at a time. The same argument
applies to any subset of the five coordinate variables. -/

open MvPolynomial Module

universe u v

namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k]
    {R : Type v} [CommRing R] [Algebra k R]

abbrev FiveForms (k : Type u) [Field k] (n : ℕ) :=
  homogeneousSubmodule (Fin 5) k n

namespace Koszul

private noncomputable def omitVar (k : Type u) [Field k] (i : Fin 5) :
    MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  aeval fun j => if j = i then 0 else X j

private lemma omit_same (i : Fin 5) :
    omitVar k i (X i) = 0 := by
  simp only [omitVar,aeval_X,if_pos rfl,if_true]

private lemma omit_other {i j : Fin 5} (ne : j ≠ i) :
    omitVar k i (X j) = X j := by
  simp only [omitVar,aeval_X,if_neg ne]

private theorem linear_split (i : Fin 5) {f : MvPolynomial (Fin 5) k}
    (hf : f ∈ FiveForms k 1) :
    omitVar k i f ∈ FiveForms k 1 ∧ ∃ a : k, f = omitVar k i f + a • X i := by
  change f ∈ homogeneousSubmodule (Fin 5) k 1 at hf
  rw [homogeneousSubmodule_one_eq_span_X] at hf
  refine Submodule.span_induction (p := fun f _ =>
    omitVar k i f ∈ FiveForms k 1 ∧ ∃ a : k, f = omitVar k i f + a • X i) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j,rfl⟩
    by_cases h : j = i
    · subst j
      rw [omit_same]
      exact ⟨Submodule.zero_mem _,1,by rw [one_smul,zero_add]⟩
    · rw [omit_other h]
      exact ⟨isHomogeneous_X _ _,0,by rw [zero_smul,add_zero]⟩
  · rw [map_zero]
    exact ⟨Submodule.zero_mem _,0,by rw [zero_smul,add_zero]⟩
  · rintro f g _ _ ⟨ff,a,ea⟩ ⟨gg,b,eb⟩
    rw [map_add]
    refine ⟨Submodule.add_mem _ ff gg,a+b,?_⟩
    rw [add_smul,add_add_add_comm,← ea,← eb]
  · rintro a f _ ⟨ff,b,e⟩
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ _ ff,a*b,by rw [mul_smul,← smul_add,← e]⟩

private theorem quadratic_split (i : Fin 5) {f : MvPolynomial (Fin 5) k}
    (hf : f ∈ FiveForms k 2) :
    omitVar k i f ∈ FiveForms k 2 ∧
      ∃ g ∈ FiveForms k 1, f = omitVar k i f + g * X i := by
  have prod : FiveForms k 1 * FiveForms k 1 = FiveForms k 2 := by
    rw [← pow_two]
    exact homogeneousSubmodule_one_pow (σ := Fin 5) k 2
  have h : f ∈ FiveForms k 1 * FiveForms k 1 := prod.symm.le hf
  refine Submodule.mul_induction_on h ?_ ?_
  · intro f hf g hg
    obtain ⟨ff,a,ea⟩ := linear_split i hf
    obtain ⟨gg,b,eb⟩ := linear_split i hg
    rw [map_mul]
    refine ⟨prod.le (Submodule.mul_mem_mul ff gg),a • g + b • omitVar k i f,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hg) (Submodule.smul_mem _ _ ff),?_⟩
    calc
      _ = (omitVar k i f + a • X i) * g := congrArg (· * g) ea
      _ = omitVar k i f * (omitVar k i g + b • X i) + (a • X i) * g := by
        rw [add_mul,← eb]
      _ = _ := by
        rw [mul_add,add_mul,add_assoc,add_comm (omitVar k i f * (b • X i)),
          mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_comm (X i) g]
  · rintro f g ⟨ff,a,ha,ea⟩ ⟨gg,b,hb,eb⟩
    rw [map_add]
    exact ⟨Submodule.add_mem _ ff gg,a+b,Submodule.add_mem _ ha hb,
      by rw [add_mul,add_add_add_comm,← ea,← eb]⟩

private theorem skew_variables (S : Finset (Fin 5))
    (B : Fin 5 → MvPolynomial (Fin 5) k) (deg : ∀ i, B i ∈ FiveForms k 2)
    (rel : ∑ i ∈ S, B i * X i = 0) :
    ∃ C : Fin 5 → Fin 5 → MvPolynomial (Fin 5) k,
      (∀ i j, C i j ∈ FiveForms k 1) ∧ (∀ i, C i i = 0) ∧
      (∀ i j, C i j = - C j i) ∧
      (∀ i ∈ S, B i = ∑ j ∈ S, C i j * X j) := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    exact ⟨fun _ _ => 0,fun _ _ => Submodule.zero_mem _,fun _ => rfl,
      fun _ _ => neg_zero.symm,by simp⟩
  | @insert i S hi ih =>
    let E := omitVar k i
    choose G hg eq using fun j => (quadratic_split i (deg j)).2
    have diff (j : Fin 5) : B j = E (B j) + G j * X i := eq j
    rw [Finset.sum_insert hi] at rel
    have erased : ∑ j ∈ S, E (B j) * X j = 0 := by
      have q := congrArg E rel
      rw [map_add,map_mul,show E (X i) = 0 from omit_same i,mul_zero,zero_add,
        map_sum,map_zero] at q
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) q
      have h : j ≠ i := fun e => hi (e ▸ hj)
      rw [map_mul,show E (X j) = X j from omit_other h]
    have row : B i = ∑ j ∈ S, -G j * X j := by
      apply mul_right_cancel₀ (X_ne_zero i)
      rw [Finset.sum_mul,eq_neg_of_add_eq_zero_left rel]
      calc
        _ = (∑ j ∈ S, E (B j) * X j) - ∑ j ∈ S, B j * X j := by rw [erased,zero_sub]
        _ = _ := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have aux (a b c d : MvPolynomial (Fin 5) k) (e : a = b+c*X i) :
              b*d-a*d = -c*d*X i := by rw [e]; ring
          exact aux _ _ _ _ (diff j)
    obtain ⟨C,lin,zero,skew,rows⟩ := ih (fun j => E (B j))
      (fun j => (quadratic_split i (deg j)).1) erased
    let D (j l : Fin 5) := if j = i then (if l = i then 0 else -G l)
      else if l = i then G j else C j l
    refine ⟨D,?_,?_,?_,?_⟩
    · intro j l
      by_cases a : j = i <;> by_cases b : l = i <;>
        simp only [D,a,b,if_pos,if_neg] <;>
        first | exact Submodule.zero_mem _ | exact Submodule.neg_mem _ (hg _)
              | exact hg _ | exact lin _ _
    · intro j
      by_cases a : j = i <;> simp [D,a,zero]
    · intro j l
      by_cases a : j = i <;> by_cases b : l = i <;> simp [D,a,b,skew j l]
    · intro j hj
      rw [Finset.sum_insert hi]
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j
        rw [show D i i = 0 by simp [D],zero_mul,zero_add,row]
        exact Finset.sum_congr rfl fun l hl => by
          have h : l ≠ i := fun e => hi (e ▸ hl)
          simp [D,h]
      · have h : j ≠ i := fun e => hi (e ▸ hj)
        rw [diff j,show E (B j) = _ from rows j hj,add_comm,show D j i = G j by simp [D,h]]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by
          have a : l ≠ i := fun e => hi (e ▸ hl)
          simp [D,h,a]

end Koszul

theorem skew_correction {U : Submodule k R} {z : Fin 5 → R}
    (gen : Submodule.span k (Set.range z) = U) (free : NoRelation k z 3)
    (S : Finset (Fin 5)) (B : Fin 5 → R) (mem : ∀ i, B i ∈ U*U)
    (rel : ∑ i ∈ S, B i * z i = 0) :
    ∃ C : Fin 5 → Fin 5 → R, (∀ i j, C i j ∈ U) ∧ (∀ i, C i i = 0) ∧
      (∀ i j, C i j = - C j i) ∧ ∀ i ∈ S, B i = ∑ j ∈ S, C i j * z j := by
  have lift (i : Fin 5) : ∃ F ∈ FiveForms k 2, aeval z F = B i := by
    change B i ∈ (homogeneousSubmodule (Fin 5) k 2).map (aeval z).toLinearMap
    rw [eval_power,gen,pow_two]
    exact mem i
  choose F hf eq using lift
  have vanish : (∑ i ∈ S, F i * X i) = 0 := by
    have h : (∑ i ∈ S, F i * X i) ∈ FiveForms k 3 :=
      Submodule.sum_mem _ fun i _ =>
        (show (F i).IsHomogeneous 2 from hf i).mul (isHomogeneous_X k i)
    refine free ⟨_,h⟩ ?_
    change aeval z (∑ i ∈ S, F i * X i) = 0
    simpa only [map_sum,map_mul,aeval_X,eq] using
      (show (∑ i ∈ S, B i * z i) = 0 from rel)
  obtain ⟨C,lin,diag,skew,rows⟩ := Koszul.skew_variables S F hf vanish
  refine ⟨fun i j => aeval z (C i j),?_,?_,?_,?_⟩
  · intro i j
    have h : aeval z (C i j) ∈
        (homogeneousSubmodule (Fin 5) k 1).map (aeval z).toLinearMap := ⟨_,lin i j,rfl⟩
    rwa [eval_power,gen,pow_one] at h
  · intro i
    change aeval z (C i i) = 0
    rw [diag i,map_zero]
  · intro i j
    change aeval z (C i j) = -aeval z (C j i)
    rw [skew i j,map_neg]
  · intro i hi
    rw [← eq i,rows i hi,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,aeval_X]

theorem pair_independent {z : Fin 5 → R} (ind : LinearIndependent k z)
    {i j : Fin 5} (ne : i ≠ j) : z i ∉ Submodule.span k {z j} := by
  simpa only [Set.image_singleton] using
    ind.notMem_span_image (show i ∉ ({j} : Set (Fin 5)) from ne)

namespace Frame

variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} (f : Frame ρ) (o : Orders V ρ)
    (free : FreeQuadrics (f.leading V 2))
    (cub : 35 ≤ finrank k ((orderSpace V ρ 2)^3 : Submodule k R))

include o in
theorem lift_axes (t : Ternary k) :
    ∃ a b c : R, a ∈ orderSpace V ρ 1 ∧ b ∈ orderSpace V ρ 1 ∧ c ∈ orderSpace V ρ 1 ∧
      f.lead 1 a = t.x ∧ f.lead 1 b = t.y ∧ f.lead 1 c = t.z := by
  have hit {x : PlaneRing k} (hx : x ∈ Forms k 1) :
      ∃ a ∈ orderSpace V ρ 1, f.lead 1 a = x := (f.leading_first o).ge hx
  obtain ⟨a,ha,ea⟩ := hit t.hx
  obtain ⟨b,hb,eb⟩ := hit t.hy
  obtain ⟨c,hc,ec⟩ := hit t.hz
  exact ⟨a,b,c,ha,hb,hc,ea,eb,ec⟩

include o cub in
theorem lift_five {l : Fin 5 → PlaneRing k}
    (mem : ∀ i, l i ∈ f.leading V 2) (ind : LinearIndependent k l) :
    ∃ z : Fin 5 → R, (∀ i, z i ∈ orderSpace V ρ 2) ∧
      (∀ i, f.lead 2 (z i) = l i) ∧ LinearIndependent k z ∧
      Submodule.span k (Set.range z) = orderSpace V ρ 2 ∧ NoRelation k z 3 := by
  obtain ⟨z,hz,eq⟩ := f.lift_family mem
  have lin := f.lift_independent eq ind
  have span := span_five o.dim_second hz lin
  refine ⟨z,hz,eq,lin,span,(no_relation_iff span 3).mpr ?_⟩
  have dim : finrank k (homogeneousSubmodule (Fin 5) k 3) = 35 := by
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  exact dim.le.trans cub

include o free in
private theorem cross_product {a b x y : R} (ha : a ∈ orderSpace V ρ 1)
    (hb : b ∈ orderSpace V ρ 1) (hx : x ∈ orderSpace V ρ 2) (hy : y ∈ orderSpace V ρ 2)
    (e : f.lead 1 a * f.lead 2 x = f.lead 1 b * f.lead 2 y) :
    a*x-b*y ∈ orderSpace V ρ 2 * orderSpace V ρ 2 := by
  have ax := order_mul ha hx
  have by' := order_mul hb hy
  have mem := (orderSpace (V*V) ρ (1+2)).sub_mem ax by'
  have vanish : f.lead (1+2) (a*x-b*y) = 0 := by
    rw [map_sub,f.lead_mul ha.2 hx.2,f.lead_mul hb.2 hy.2,e,sub_self]
  rw [show (1+2 : ℕ) = 3 from rfl] at mem vanish
  exact f.correct_product o free (f.double_products o free) (x := a*x-b*y) mem vanish

private theorem sum_last {A : Type*} [AddCommMonoid A] (g : Fin 5 → A) :
    ∑ i ∈ ({2,3,4} : Finset (Fin 5)), g i = g 2 + (g 3 + g 4) := by
  rw [Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3,4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.sum_singleton]

include o free cub in
private theorem no_diagonal (t : Ternary k)
    (mem : ∀ i, t.flat i ∈ f.leading V 2) : False := by
  obtain ⟨a,b,c,ha,hb,hc,ea,eb,ec⟩ := f.lift_axes o t
  obtain ⟨z,hz,eq,lin,gen,nr⟩ := f.lift_five o cub mem t.flat_independent
  have e₂ : f.lead 2 (z 2) = t.z*t.z := eq 2
  have e₃ : f.lead 2 (z 3) = t.x*t.z := eq 3
  have e₄ : f.lead 2 (z 4) = t.y*t.z := eq 4
  let U := orderSpace V ρ 2
  let B : Fin 5 → R := ![0,0,b*z 3-a*z 4,c*z 4-b*z 2,a*z 2-c*z 3]
  have mb (i : Fin 5) : B i ∈ U*U := by
    fin_cases i
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · exact f.cross_product o free hb ha (hz 3) (hz 4) (by rw [ea,eb,e₃,e₄]; ring)
    · exact f.cross_product o free hc hb (hz 4) (hz 2) (by rw [eb,ec,e₂,e₄]; ring)
    · exact f.cross_product o free ha hc (hz 2) (hz 3) (by rw [ea,ec,e₂,e₃]; ring)
  have rel : ∑ i ∈ ({2,3,4} : Finset (Fin 5)), B i * z i = 0 := by
    rw [sum_last]
    change (b*z 3-a*z 4)*z 2+((c*z 4-b*z 2)*z 3+(a*z 2-c*z 3)*z 4) = 0
    ring
  obtain ⟨C,hC,diag,_,rows⟩ := skew_correction gen nr _ B mb rel
  have e := rows 4 (by decide)
  rw [sum_last,diag,zero_mul,add_zero] at e
  change a*z 2-c*z 3 = C 4 2*z 2 + C 4 3*z 3 at e
  have h : z 2*(a-C 4 2) = z 3*(c+C 4 3) := by linear_combination e
  have dep := o.primitive.line (hz 2).1 (hz 3).1 (lin.ne_zero 2)
    (pair_independent lin (by decide : (3 : Fin 5) ≠ 2))
    (V.sub_mem ha.1 (hC 4 2).1) (V.add_mem hc.1 (hC 4 3).1) h
  obtain ⟨d,ed⟩ := Submodule.mem_span_singleton.mp dep
  have vanish := congrArg (f.lead 1) ed
  rw [map_smul,map_add,f.lead_high 1 (hz 2).2,f.lead_high 1 (hC 4 3).2,smul_zero,
    add_zero,ec] at vanish
  exact t.nz vanish.symm

include o free cub in
theorem spin_tuple :
    ∃ (t : Ternary k) (z : Fin 5 → R), (∀ i, z i ∈ orderSpace V ρ 2) ∧
      (∀ i, f.lead 2 (z i) = t.spin i) ∧ LinearIndependent k z ∧
      Submodule.span k (Set.range z) = orderSpace V ρ 2 ∧ NoRelation k z 3 := by
  have le := f.leading_le V 2
  have rank := f.second_rank o free
  obtain ⟨t,d|d⟩ := ternary_alternatives le rank free
  · exact (f.no_diagonal o free cub t (t.flat_mem le rank d)).elim
  · exact ⟨t,f.lift_five o cub (t.spin_mem le rank d) t.spin_independent⟩

end Frame
end FanoThreefolds.PanelE.GenusSevenRecognition
