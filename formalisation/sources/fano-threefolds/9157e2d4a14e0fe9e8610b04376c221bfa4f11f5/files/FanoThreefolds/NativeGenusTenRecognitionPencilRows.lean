import FanoThreefolds.NativeGenusTenRecognitionPencilMinors

/-! The two rows have no proportional evaluations at nonzero vectors.
This uses the primitivity of hyperplane sections on the original threefold. -/

open Matrix Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition

open Rows Sym
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {J : Jets V} {P : Pencil J}

section

variable {W : Type*} [AddCommGroup W] [Module k W] {n : ℕ}

theorem linear_mem (E : Submodule k W) {x : Fin n → W} (mem : ∀ i, x i ∈ E)
    (a : Fin n → k) : Fintype.linearCombination k x a ∈ E := by
  rw [Fintype.linearCombination_apply]
  exact E.sum_mem fun i _ => E.smul_mem (a i) (mem i)

theorem span_comb (x : Fin n → W) (a : Fin n → k) :
    Fintype.linearCombination k x a ∈ Submodule.span k (Set.range x) :=
  linear_mem (Submodule.span k (Set.range x)) (x := x)
    (fun i => Submodule.subset_span (Set.mem_range_self i)) a

end

namespace Blocks
variable (B : Blocks P)

/-- The four-dimensional space of entries of the two rows. -/
noncomputable def directions : Submodule k R :=
  Submodule.span k ({B.F.y 2,B.F.y 4} : Set R) ⊔ J.third

theorem direction_bound : finrank k B.directions ≤ 4 := by
  classical
  letI : Module.Finite k J.third := Module.finite_of_finrank_pos
    (by rw [J.third_dimension]; decide)
  let U := Submodule.span k ({B.F.y 2,B.F.y 4} : Set R)
  letI : Module.Finite k U := Module.Finite.of_fg
    (Submodule.fg_span ((Set.finite_singleton (B.F.y 4)).insert (B.F.y 2)))
  have low : finrank k U ≤ 2 := by
    refine (finrank_span_le_card ({B.F.y 2,B.F.y 4} : Set R)).trans ?_
    rw [Set.toFinset_insert,Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have eq := Submodule.finrank_add_le_finrank_add_finrank U J.third
  rw [J.third_dimension] at eq
  change finrank k (U ⊔ J.third : Submodule k R) ≤ 4
  omega

theorem direction_mem : B.directions ≤ J.U := by
  apply sup_le _ inf_le_left
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | h
  · exact B.F.ym 2
  rw [Set.mem_singleton_iff.mp h]
  exact B.F.ym 4

theorem direction_u : B.F.y 2 ∈ B.directions :=
  Submodule.mem_sup_left (Submodule.subset_span (by simp))

theorem direction_v : B.F.y 4 ∈ B.directions :=
  Submodule.mem_sup_left (Submodule.subset_span (by simp))

theorem third_sub : J.third ≤ B.directions := le_sup_right

theorem top_direction (i : Fin 3) : B.top i ∈ B.directions := by
  fin_cases i
  · exact B.third_sub (B.wm 4)
  · exact B.directions.add_mem (B.directions.sub_mem B.direction_v
      (B.third_sub (B.wm 2))) (B.third_sub (B.wm 5))
  exact B.directions.neg_mem (B.directions.add_mem B.direction_u (B.third_sub (B.wm 3)))

theorem bottom_direction (i : Fin 3) : B.bottom i ∈ B.directions := by
  fin_cases i
  · exact B.directions.neg_mem (B.directions.add_mem B.direction_v (B.third_sub (B.wm 2)))
  · exact B.directions.add_mem (B.directions.sub_mem B.direction_u (B.third_sub (B.wm 3)))
      (B.third_sub (B.wm 0))
  exact B.third_sub (B.wm 1)

noncomputable def pole : R →ₗ[k] k := (aeval ![0,0,(1 : k)]).toLinearMap.comp J.r2

theorem pole_r : pole (J := J) B.r = 1 := by
  change aeval ![0,0,(1 : k)] (J.r2 B.r) = 1
  rw [B.r_read]
  simp [basisSquare,Sym.sq,aeval_X]

theorem rn : B.r ≠ 0 := by
  intro h
  have e := B.pole_r
  rw [h,map_zero] at e
  exact zero_ne_one e

theorem pole_zero {x} (hx : x ∈ B.directions) : pole (J := J) x = 0 := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hy
  change aeval ![0,0,(1 : k)] (J.r2 (a • B.F.y 2 + b • B.F.y 4 + z)) = 0
  have z0 : J.r2 z = 0 := hz.2
  simp [map_add,map_smul,z0,B.F.read_y,Sym.sq,aeval_X]

theorem entryU (i : Fin 3) : B.entries i ∈ J.U := by
  fin_cases i
  · exact B.F.ym 0
  · exact B.F.ym 1
  exact B.F.ym 3

theorem entries_independent : LinearIndependent k B.entries := by
  let f : Fin 3 → Fin 6 := ![0,1,3]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f]
  have eq : B.entries = B.F.y ∘ f := by funext i; fin_cases i <;> rfl
  rw [eq]
  exact B.F.independent.comp f inj

variable [IsDomain R]

theorem no_product (pr : Primitive V) {x y z : R} (hx : x ∈ B.directions)
    (hy : y ∈ B.directions) (hz : z ∈ J.U) (eq : B.r*z = x*y) : z = 0 := by
  by_contra nz
  have prod : x*y ≠ 0 := eq.symm.trans_ne (mul_ne_zero B.rn nz)
  have atzero (w : R) (hw : w ∈ B.directions) (nw : w ≠ 0) :
      w ∉ Submodule.span k {B.r} := by
    intro mem
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
    have h := congrArg (pole (J := J)) ha
    rw [map_smul,B.pole_r,B.pole_zero hw,smul_eq_mul,mul_one] at h
    exact nw (ha.symm.trans (by rw [h,zero_smul]))
  exact atzero y hy (right_ne_zero_of_mul prod) (pr.line (J.UV B.rm)
    (J.UV (B.direction_mem hx)) B.rn (atzero x hx (left_ne_zero_of_mul prod))
    (J.UV hz) (J.UV (B.direction_mem hy)) eq)

set_option maxHeartbeats 500000 in
theorem determinant (pr : Primitive V) (a b : Vec k) :
    B.r * Fintype.linearCombination k B.entries (brackets a b) =
      Fintype.linearCombination k B.top a * Fintype.linearCombination k B.bottom b -
      Fintype.linearCombination k B.bottom a * Fintype.linearCombination k B.top b := by
  have h := (B.equations pr).1
  simp only [Fintype.linearCombination_apply,Finset.mul_sum,mul_smul_comm,h]
  simp [Fin.sum_univ_succ,brackets,Algebra.smul_def]
  ring

private theorem vanish (a : Vec k) (h : ∀ b : Vec k,
    Fintype.linearCombination k B.entries (brackets a b) = 0) : a = 0 := by
  have e (b) : brackets a b = 0 := B.entries_independent.fintypeLinearCombination_injective
    ((h b).trans (map_zero _).symm)
  have h0 : a 0 = 0 := by simpa [brackets] using congrFun (e ![0,1,0]) 2
  have h1 : a 1 = 0 := by simpa [brackets] using congrFun (e ![0,0,1]) 0
  have h2 : a 2 = 0 := by simpa [brackets] using congrFun (e ![1,0,0]) 1
  funext i
  fin_cases i <;> assumption

theorem regular (pr : Primitive V) (a : Vec k) (na : a ≠ 0) :
    LinearIndependent k ![Fintype.linearCombination k B.top a,
      Fintype.linearCombination k B.bottom a] := by
  have tm := linear_mem B.directions B.top_direction
  have bm := linear_mem B.directions B.bottom_direction
  apply independent_pair.mpr
  constructor
  · intro ha
    apply na
    apply B.vanish
    intro b
    refine B.no_product pr (bm a) (B.directions.neg_mem (tm b))
      (linear_mem J.U B.entryU _) ?_
    rw [B.determinant pr,ha,zero_mul,zero_sub,mul_neg]
  intro c hc
  apply na
  apply B.vanish
  intro b
  refine B.no_product pr (tm a) (B.directions.sub_mem (bm b) (B.directions.smul_mem c (tm b)))
    (linear_mem J.U B.entryU _) ?_
  rw [B.determinant pr,← hc,mul_sub,mul_smul_comm,smul_mul_assoc]

end Blocks
end FanoThreefolds.PanelE.GenusTenRecognition
