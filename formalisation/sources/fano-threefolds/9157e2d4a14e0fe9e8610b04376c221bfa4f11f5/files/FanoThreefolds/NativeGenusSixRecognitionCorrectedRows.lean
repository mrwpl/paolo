import FanoThreefolds.NativeGenusSixRecognitionRowCancellation

/-! The difference between the last three doubles and the signed minors
has order at least three. Multiplication by either row gives its scalar
error, so both equations can be read in order four. -/

open Module MvPolynomial
open scoped Pointwise

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ}
  {x : Fin 3 → R} {y : Fin 4 → R} {A B : Ternary k}
  {U T : Fin 3 → R} {c d : k}

/-- Affine Plücker data retain the original coordinate reading and the chosen
jets. The pivot section has value one at the mark. -/
structure PluckerFrame (V : Submodule k R) {ρ : R →ₐ[k] k} (f : Frame ρ) where
  x : Fin 3 → R
  y : Fin 4 → R
  A : Ternary k
  B : Ternary k
  U : Fin 3 → R
  T : Fin 3 → R
  w : R
  basis : JetBasis V f x y
  rows : MinorRows (f.leading V 2) A B
  leading : ∀ i : Fin 3, f.lead 2 (y i.succ) = signedMinors A B i
  left : RowLift V f x y A U 0
  right : RowLift V f x y B T 0
  pivot : w ∈ V
  value : ρ w = 1
  minors : ∀ i : Fin 3, signedMinors U T i = w * y i.succ

/-- Proportionality of the minors to the common kernel vector. -/
theorem proportional_minors {Y : Fin 3 → R} (a : ∑ i, U i * Y i = 0)
    (b : ∑ i, T i * Y i = 0) (i : Fin 3) :
    Y 0 * signedMinors U T i = Y i * signedMinors U T 0 := by
  simp only [Fin.sum_univ_three] at a b
  fin_cases i
  · rfl
  · simp [signedMinors]
    linear_combination U 2 * b - T 2 * a
  · simp [signedMinors]
    linear_combination T 1 * a - U 1 * b

namespace RowLift

theorem minors_mem (u : RowLift V f x y A U c) (t : RowLift V f x y B T d) (i : Fin 3) :
    signedMinors U T i ∈ orderSpace (V*V) ρ 2 := by
  have prod (i j : Fin 3) : U i * T j ∈ orderSpace (V*V) ρ (1+1) :=
    order_mul (V := V) (U := V) (ρ := ρ) (n := 1) (m := 1)
      (x := U i) (y := T j) (u.mem i) (t.mem j)
  fin_cases i
  · exact (orderSpace (V*V) ρ 2).sub_mem (prod 1 2) (prod 2 1)
  · exact (orderSpace (V*V) ρ 2).sub_mem (prod 2 0) (prod 0 2)
  · exact (orderSpace (V*V) ρ 2).sub_mem (prod 0 1) (prod 1 0)

variable [CharZero k]

theorem minors_lead (u : RowLift V f x y A U c) (t : RowLift V f x y B T d) (i : Fin 3) :
    f.lead 2 (signedMinors U T i) = signedMinors A B i := by
  have prod (i j) : f.lead 2 (U i * T j) = A i * B j :=
    (f.lead_mul (u.mem i).2 (t.mem j).2).trans
      (congrArg₂ (· * ·) (u.leading i) (t.leading j))
  fin_cases i <;> simp [signedMinors,map_sub,prod]

private theorem read_error (u : RowLift V f x y A U c)
    (hy : y 0 ∈ orderSpace V ρ 2) {F : Fin 3 → R}
    (dot : ∑ i, U i * F i = 0)
    (high : ∀ i : Fin 3, y i.succ - F i ∈ RingHom.ker ρ ^ 3) :
    ∑ i, A i * f.lead 3 (y i.succ - F i) = c • (f.lead 2 (y 0))^2 := by
  have ident : (∑ i : Fin 3, U i * (y i.succ - F i)) = c • (y 0)^2 := by
    simp only [mul_sub,Finset.sum_sub_distrib,u.relation,dot,sub_zero]
  have prod (i : Fin 3) :
      f.lead 4 (U i * (y i.succ - F i)) = A i * f.lead 3 (y i.succ - F i) :=
    (f.lead_mul (u.mem i).2 (high i)).trans (congrArg (fun z => z * f.lead 3 (y i.succ - F i)) (u.leading i))
  have square : f.lead 4 ((y 0)^2) = (f.lead 2 (y 0))^2 := by
    rw [pow_two,pow_two]
    exact f.lead_mul hy.2 hy.2
  simpa only [map_sum,prod,map_smul,square] using congrArg (f.lead 4) ident

/-- Neither lifted row requires a square of the complementary double. -/
theorem constants_zero [IsAlgClosed k] (u : RowLift V f x y A U c) (t : RowLift V f x y B T d)
    (S : JetBasis V f x y) (rows : MinorRows (f.leading V 2) A B)
    (eq : ∀ i : Fin 3, f.lead 2 (y i.succ) = signedMinors A B i) : c = 0 ∧ d = 0 := by
  have high (i : Fin 3) : y i.succ - signedMinors U T i ∈ RingHom.ker ρ ^ 3 := by
    have mem : y i.succ - signedMinors U T i ∈ RingHom.ker ρ ^ 2 :=
      (RingHom.ker ρ ^ 2 : Ideal R).sub_mem (S.doubles i.succ).2 (u.minors_mem t i).2
    exact (f.lead_eq_zero_iff mem).mp (by rw [map_sub,eq,u.minors_lead t,sub_self])
  let D : Ternary k := fun i => f.lead 3 (y i.succ - signedMinors U T i)
  have a : ∑ i, A i * D i = c • (f.lead 2 (y 0))^2 :=
    u.read_error (S.doubles 0) (signedMinors_left U T) high
  have b : ∑ i, B i * D i = d • (f.lead 2 (y 0))^2 :=
    t.read_error (S.doubles 0) (signedMinors_right U T) high
  refine Ternary.cancellation rows a b ?_ (S.first_or_binary rows eq)
  intro p np van
  apply S.complement_nonzero p np
  intro i
  rw [eq]
  exact van i

end RowLift

variable [CharZero k] [IsAlgClosed k] [IsDomain R]

theorem JetBasis.corrected_rows (S : JetBasis V f x y) (rows : MinorRows (f.leading V 2) A B)
    (eq : ∀ i : Fin 3, f.lead 2 (y i.succ) = signedMinors A B i) :
    ∃ U T : Fin 3 → R, RowLift V f x y A U 0 ∧ RowLift V f x y B T 0 := by
  obtain ⟨U,T,c,d,u,t⟩ := S.lift_minors rows eq
  obtain ⟨rfl,rfl⟩ := u.constants_zero t S rows eq
  exact ⟨U,T,u,t⟩

/-- Primitive division is applied to two individual double sections,
inside the actual affine coordinate algebra. -/
theorem JetBasis.recover_pivot (S : JetBasis V f x y) (rows : MinorRows (f.leading V 2) A B)
    (eq : ∀ i : Fin 3, f.lead 2 (y i.succ) = signedMinors A B i)
    (u : RowLift V f x y A U 0) (t : RowLift V f x y B T 0) :
    ∃ w ∈ V, ρ w = 1 ∧ ∀ i : Fin 3, signedMinors U T i = w * y i.succ := by
  let Y : Fin 3 → R := fun i => y i.succ
  have lin : LinearIndependent k Y := S.independent.comp Fin.succ (Fin.succ_injective _)
  have out : Y 1 ∉ Submodule.span k {Y 0} := by
    simpa only [Set.image_singleton] using
      lin.notMem_span_image (show (1 : Fin 3) ∉ ({0} : Set (Fin 3)) from (by decide : (1 : Fin 3) ≠ 0))
  have a : ∑ i, U i * Y i = 0 := u.relation.trans (zero_smul _ _)
  have b : ∑ i, T i * Y i = 0 := t.relation.trans (zero_smul _ _)
  have prop := proportional_minors a b
  have mem (i) : Y i ∈ orderSpace V ρ 2 := S.doubles i.succ
  obtain ⟨w,hw,ew⟩ := S.orders.primitive.quad (mem 0).1 (mem 1).1 (lin.ne_zero 0) out
    (u.minors_mem t 1).1 (u.minors_mem t 0).1 (prop 1)
  have all (i : Fin 3) : signedMinors U T i = w * Y i := by
    apply mul_left_cancel₀ (lin.ne_zero 0)
    rw [prop i,ew]
    ring
  refine ⟨w,hw,?_,all⟩
  have e := congrArg (f.lead 2) (all 0)
  rw [u.minors_lead t,f.lead_scaled 2 w (mem 0).2,f.lead_zero] at e
  have e0 : f.lead 2 (Y 0) = signedMinors A B 0 := eq 0
  rw [e0] at e
  apply MvPolynomial.C_injective (Fin 3) k
  exact mul_right_cancel₀ (rows.independent.ne_zero 0) (e.symm.trans (by rw [map_one,one_mul]))

theorem ChartOrders.plucker_frame (o : ChartOrders V ρ) (f : Frame ρ)
    (free : FreeQuadrics (f.leading V 2)) : Nonempty (PluckerFrame V f) := by
  obtain ⟨A,B,x,y,rows,S,eq⟩ := o.minor_basis f free
  obtain ⟨U,T,u,t⟩ := S.corrected_rows rows eq
  obtain ⟨w,hw,one,prod⟩ := S.recover_pivot rows eq u t
  exact ⟨⟨x,y,A,B,U,T,w,S,rows,eq,u,t,hw,one,prod⟩⟩

end FanoThreefolds.PanelE.GenusSixRecognition
