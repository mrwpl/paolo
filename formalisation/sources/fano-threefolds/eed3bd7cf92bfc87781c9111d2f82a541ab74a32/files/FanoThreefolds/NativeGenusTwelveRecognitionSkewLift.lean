import FanoThreefolds.NativeGenusTwelveRecognitionCubicIndependence

/-! Skew correction and exclusion of a common factor on three independent
cubic jets at the extremal quintic product rank. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

theorem pick_outside (K E : Submodule k R) [FiniteDimensional k E]
    (gt : finrank k E < finrank k K) : ∃ x ∈ K, x ∉ E := by
  by_contra! h
  have le : K ≤ E := fun _ hx => h _ hx
  exact gt.not_ge (Submodule.finrank_mono le)

private theorem span_four {A : Type*} [AddCommGroup A] [Module k A]
    {V : Submodule k A} (rank : finrank k V = 4) {v : Fin 4 → A}
    (mem : ∀ i, v i ∈ V) (ind : LinearIndependent k v) :
    Submodule.span k (Set.range v) = V := by
  letI : FiniteDimensional k V := Module.finite_of_finrank_pos (by rw [rank]; decide)
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact mem i)) ?_
  rw [finrank_span_eq_card ind,Fintype.card_fin,rank] <;> decide

private theorem sum_last {A : Type*} [AddCommMonoid A] (g : Fin 4 → A) :
    ∑ i ∈ ({1,2,3} : Finset (Fin 4)), g i = g 1 + (g 2 + g 3) := by
  rw [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2,3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.sum_singleton]

namespace Frame

variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} (f : Frame ρ) (o : Orders V ρ)

theorem lift_family {ι : Type*} {a : ι → PlaneRing k} {n : ℕ}
    (mem : ∀ i, a i ∈ f.leading V n) :
    ∃ z : ι → R, (∀ i, z i ∈ orderSpace V ρ n) ∧ ∀ i, f.lead n (z i) = a i := by
  choose z hz ez using (show ∀ i, ∃ b ∈ orderSpace V ρ n, f.lead n b = a i from mem)
  exact ⟨z,hz,ez⟩

theorem lift_independent {ι : Type*} {a : ι → PlaneRing k} {z : ι → R} {n : ℕ}
    (eq : ∀ i, f.lead n (z i) = a i) (lin : LinearIndependent k a) :
    LinearIndependent k z := by
  apply LinearIndependent.of_comp (f.lead n)
  rwa [show f.lead n ∘ z = a from funext eq]

include o in
theorem lift_triples {a : Fin 4 → PlaneRing k} (mem : ∀ i, a i ∈ f.leading V 3)
    (ind : LinearIndependent k a) :
    ∃ z : Fin 4 → R, (∀ i, z i ∈ orderSpace V ρ 3) ∧ (∀ i, f.lead 3 (z i) = a i) ∧
      LinearIndependent k z ∧ Submodule.span k (Set.range z) = orderSpace V ρ 3 := by
  obtain ⟨z,hz,eq⟩ := f.lift_family mem
  have lin := f.lift_independent eq ind
  exact ⟨z,hz,eq,lin,span_four (f.dim_third o) hz lin⟩

include o in
/-- Independence in degree three forces the correction of any three
proportionality equations to be a skew linear combination of those sections. -/
theorem three_crosses {z : Fin 4 → R} (hz : ∀ i, z i ∈ orderSpace V ρ 3)
    (lin : LinearIndependent k z) (gen : Submodule.span k (Set.range z) = orderSpace V ρ 3)
    {a b c : R} (ha : a ∈ V) (hb : b ∈ V)
    (bc : b*z 3-c*z 2 ∈ orderSpace V ρ 3 * orderSpace V ρ 3)
    (ca : c*z 1-a*z 3 ∈ orderSpace V ρ 3 * orderSpace V ρ 3)
    (ab : a*z 2-b*z 1 ∈ orderSpace V ρ 3 * orderSpace V ρ 3) :
    f.lead 2 a = 0 := by
  let B : Fin 4 → R := ![0,b*z 3-c*z 2,c*z 1-a*z 3,a*z 2-b*z 1]
  have mb (i : Fin 4) : B i ∈ orderSpace V ρ 3 * orderSpace V ρ 3 := by
    fin_cases i
    · exact Submodule.zero_mem _
    · exact bc
    · exact ca
    · exact ab
  have rel : ∑ i ∈ ({1,2,3} : Finset (Fin 4)), B i * z i = 0 := by
    rw [sum_last]
    change (b*z 3-c*z 2)*z 1+((c*z 1-a*z 3)*z 2+(a*z 2-b*z 1)*z 3) = 0
    ring
  obtain ⟨C,hC,diag,_,rows⟩ := skew_correction gen (f.triple_cubic o gen) _ B mb rel
  have e := rows 3 (by decide)
  rw [sum_last,diag,zero_mul,add_zero] at e
  change a*z 2-b*z 1 = C 3 1*z 1 + C 3 2*z 2 at e
  have h : z 1*(b+C 3 1) = z 2*(a-C 3 2) := by linear_combination -e
  have dep := o.primitive.line (hz 1).1 (hz 2).1 (lin.ne_zero 1)
    (pair_independent lin (by decide : (2 : Fin 4) ≠ 1))
    (V.add_mem hb (hC 3 1).1) (V.sub_mem ha (hC 3 2).1) h
  obtain ⟨d,ed⟩ := Submodule.mem_span_singleton.mp dep
  have vanish := congrArg (f.lead 2) ed
  rw [map_smul,map_sub,f.lead_high 2 (hz 1).2,f.lead_high 2 (hC 3 2).2,smul_zero,
    sub_zero] at vanish
  exact vanish.symm

variable (low : 15 ≤ finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k)))
include o low

private theorem cross_product {a b x y : R} (ha : a ∈ orderSpace V ρ 2)
    (hb : b ∈ orderSpace V ρ 2) (hx : x ∈ orderSpace V ρ 3) (hy : y ∈ orderSpace V ρ 3)
    (e : f.lead 2 a * f.lead 3 x = f.lead 2 b * f.lead 3 y) :
    a*x-b*y ∈ orderSpace V ρ 3 * orderSpace V ρ 3 := by
  have mem := (orderSpace (V*V) ρ (2+3)).sub_mem (order_mul (n := 2) (m := 3) ha hx) (order_mul (n := 2) (m := 3) hb hy)
  have vanish : f.lead (2+3) (a*x-b*y) = 0 := by
    rw [map_sub,f.lead_mul (n := 2) (m := 3) ha.2 hx.2,
      f.lead_mul (n := 2) (m := 3) hb.2 hy.2,e,sub_self]
  rw [f.sixth_products o low]
  exact ⟨mem.1,(f.lead_eq_zero_iff mem.2).mp vanish⟩

/-- Three independent cubic jets cannot be proportional to a nonzero
triple of quadratic forms. -/
theorem no_proportional_triple (C P : Fin 3 → PlaneRing k)
    (hc : ∀ i, C i ∈ f.leading V 3) (ind : LinearIndependent k C)
    (hp : ∀ i, P i ∈ Forms k 2)
    (rel : ∀ i j, P i * C j = P j * C i) :
    P 0 = 0 := by
  have lt : finrank k (Submodule.span k (Set.range C)) < finrank k (f.leading V 3) := by
    rw [finrank_span_eq_card ind,Fintype.card_fin,f.leading_third_rank o]
    decide
  letI : FiniteDimensional k (Submodule.span k (Set.range C)) :=
    Module.finite_of_finrank_pos (by rw [finrank_span_eq_card ind,Fintype.card_fin]; decide)
  obtain ⟨c,hc₀,nc⟩ := pick_outside _ _ lt
  let w : Fin 4 → PlaneRing k := Fin.cons c C
  have hw (i : Fin 4) : w i ∈ f.leading V 3 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hc₀
    · exact hc j
  obtain ⟨z,hz,eq,lin,gen⟩ := f.lift_triples o hw (ind.finCons nc)
  obtain ⟨y,hy,ey⟩ := f.lift_family (a := P) (n := 2)
    (fun i => (f.leading_second o).ge (hp i))
  have e₁ : f.lead 3 (z 1) = C 0 := eq 1
  have e₂ : f.lead 3 (z 2) = C 1 := eq 2
  have e₃ : f.lead 3 (z 3) = C 2 := eq 3
  exact (ey 0).symm.trans (f.three_crosses o hz lin gen (a := y 0) (b := y 1) (c := y 2)
    (hy 0).1 (hy 1).1
    (f.cross_product o low (hy 1) (hy 2) (hz 3) (hz 2) (by rw [ey,ey,e₃,e₂]; exact rel 1 2))
    (f.cross_product o low (hy 2) (hy 0) (hz 1) (hz 3) (by rw [ey,ey,e₁,e₃]; exact rel 2 0))
    (f.cross_product o low (hy 0) (hy 1) (hz 2) (hz 1) (by rw [ey,ey,e₂,e₁]; exact rel 0 1)))

theorem no_three_multiples (C : Fin 3 → PlaneRing k) (hc : ∀ i, C i ∈ f.leading V 3)
    (ind : LinearIndependent k C) (h : PlaneRing k)
    (mul : ∀ i, ∃ P ∈ Forms k 2, C i = h*P) : False := by
  choose P hp he using mul
  have zero := f.no_proportional_triple o low C P hc ind hp (fun i j => by
    rw [he i,he j]
    ring)
  exact ind.ne_zero 0 ((he 0).trans (by rw [zero,mul_zero]))

end Frame

namespace Exterior

variable {S : Type*} [CommRing S]

def entries (M : Fin 4 → Fin 4 → S) : Fin 6 → S :=
  ![M 0 1,M 0 2,M 0 3,M 1 2,M 1 3,M 2 3]

def matrix (x : Fin 6 → S) : Fin 4 → Fin 4 → S :=
  ![![0,x 0,x 1,x 2],![-x 0,0,x 3,x 4],![-x 1,-x 3,0,x 5],![-x 2,-x 4,-x 5,0]]

def row (x : Fin 6 → S) (z : Fin 4 → S) (i : Fin 4) : S :=
  ∑ j, matrix x i j * z j

theorem lift_matrix (M : Fin 4 → Fin 4 → R) (diag : ∀ i, M i i = 0)
    (skew : ∀ i j, M i j = -M j i) : matrix (entries M) = M := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (diag _).symm | exact (skew _ _).symm

theorem entry_matrix (x : Fin 6 → R) : entries (matrix x) = x := by
  funext i
  fin_cases i <;> rfl

theorem diagonal (x : Fin 6 → R) (i : Fin 4) : matrix x i i = 0 := by
  fin_cases i <;> rfl

theorem skew (x : Fin 6 → R) (i j : Fin 4) :
    matrix x i j = -matrix x j i := by
  fin_cases i <;> fin_cases j <;> simp [matrix]

theorem row_sum (x : Fin 6 → R) (z : Fin 4 → R) :
    ∑ i, row x z i * z i = 0 := by
  simp only [row,Fin.sum_univ_succ]
  simp [matrix]
  ring
theorem matrix_mem {k : Type u} [Field k] [Algebra k R] {U : Submodule k R}
    {x : Fin 6 → R} (h : ∀ i, x i ∈ U) (i j : Fin 4) : matrix x i j ∈ U := by
  fin_cases i <;> fin_cases j <;>
    first | exact U.zero_mem | exact h _ | exact U.neg_mem (h _)
theorem map_matrix {k : Type u} [Field k] [Algebra k R]
    {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₗ[k] S)
    (x : Fin 6 → R) (i j : Fin 4) :
    φ (matrix x i j) = matrix (φ ∘ x) i j := by
  fin_cases i <;> fin_cases j <;> simp [matrix]

end Exterior

namespace Frame
open Exterior

variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} (f : Frame ρ) (o : Orders V ρ)
    (low : 15 ≤ finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k)))

set_option maxHeartbeats 450000 in
include o low in
private theorem row_correctable {x : Fin 6 → R} {z : Fin 4 → R}
    (hx : ∀ i, x i ∈ orderSpace V ρ 2) (hz : ∀ i, z i ∈ orderSpace V ρ 3)
    (i : Fin 4) (h : row (f.lead 2 ∘ x) (f.lead 3 ∘ z) i = 0) :
    row x z i ∈ orderSpace V ρ 3 * orderSpace V ρ 3 := by
  have entry (j : Fin 4) : matrix x i j ∈ orderSpace V ρ 2 := matrix_mem hx i j
  have term (j : Fin 4) : matrix x i j * z j ∈ orderSpace (V*V) ρ (2+3) :=
    order_mul (n := 2) (m := 3) (entry j) (hz j)
  have mem : row x z i ∈ orderSpace (V*V) ρ (2+3) := by
    unfold row
    exact Submodule.sum_mem _ fun j _ => term j
  have van : f.lead (2+3) (row x z i) = 0 := by
    unfold row at h ⊢
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [f.lead_mul (n := 2) (m := 3) (entry j).2 (hz j).2,map_matrix] <;> rfl
  rw [f.sixth_products o low]
  exact ⟨mem.1,(f.lead_eq_zero_iff mem.2).mp van⟩

include o low in
theorem lift_skew {z : Fin 4 → R} (hz : ∀ i, z i ∈ orderSpace V ρ 3)
    (gen : Submodule.span k (Set.range z) = orderSpace V ρ 3)
    {A : Fin 6 → PlaneRing k} (ha : ∀ i, A i ∈ Forms k 2)
    (ann : ∀ i, row A (f.lead 3 ∘ z) i = 0) :
    ∃ x : Fin 6 → R, (∀ i, x i ∈ orderSpace V ρ 2) ∧
      f.lead 2 ∘ x = A ∧ ∀ i, row x z i = 0 := by
  obtain ⟨l,hl,e⟩ := f.lift_family (a := A) (n := 2)
    (fun i => (f.leading_second o).ge (ha i))
  have el : f.lead 2 ∘ l = A := funext e
  have hit (i : Fin 4) : row l z i ∈ orderSpace V ρ 3 * orderSpace V ρ 3 := by
    apply f.row_correctable o low hl hz
    rw [el]
    exact ann i
  obtain ⟨C,hC,diag,anti,eq⟩ := skew_correction gen (f.triple_cubic o gen) Finset.univ
    (row l z) hit (row_sum l z)
  let M (i j : Fin 4) := matrix l i j - C i j
  have zero (i) : M i i = 0 := by simp only [M,diagonal,diag,sub_self]
  have neg (i j) : M i j = -M j i := by
    simp only [M]
    rw [Exterior.skew l i j,anti i j]
    abel
  have repr := lift_matrix M zero neg
  have mem (i j) : M i j ∈ orderSpace V ρ 2 :=
    Submodule.sub_mem _ (matrix_mem hl i j)
      (orderSpace_anti V ρ (by decide : 2 ≤ 3) (hC i j))
  have lead (i j) : f.lead 2 (M i j) = matrix A i j := by
    change f.lead 2 (matrix l i j - C i j) = _
    rw [map_sub,f.lead_high 2 (hC i j).2,sub_zero,map_matrix,el]
  refine ⟨entries M,?_,?_,?_⟩
  · intro i
    fin_cases i <;> exact mem _ _
  · refine Eq.trans ?_ (entry_matrix _)
    funext i
    fin_cases i <;> exact lead _ _
  · intro i
    rw [row,repr]
    simp only [M,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (eq i (Finset.mem_univ i))

end Frame
end FanoThreefolds.PanelE.GenusTwelveRecognition
