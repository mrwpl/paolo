import FanoThreefolds.NativeGenusTwelveRecognitionSkewCone
import FanoThreefolds.NativeGenusTwelveRecognitionAdmissibleNet

/-! The mixed trace has exactly three free parameters. Surjectivity
in the other nine directions gives all linear and quadratic jets, and
the recovered four cubics then finish the span comparison. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open Readings Exterior Elimination
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ}
  {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
  {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R}

namespace Net
variable {W : Submodule k (PlaneRing k)} (lin : LinearMinors W L)
    (onto : Function.Surjective (tangentEquations lin))
include onto

theorem single_trace (b : Fin 3) (g : PlaneRing k) (hg : g ∈ Forms k 1) :
    ∃ C : Mixed k, ∀ i, trace C L i = if b = i then g else 0 := by
  obtain ⟨C,e⟩ := onto (fun i => if b = i then ⟨g,hg⟩ else 0)
  refine ⟨C,fun i => ?_⟩
  have t : tangentEquations lin C i = if b = i then ⟨g,hg⟩ else 0 := congrFun e i
  split
  next h => rw [if_pos h] at t; exact congrArg Subtype.val t
  next h => rw [if_neg h] at t; exact congrArg Subtype.val t

theorem linear_span (S : Submodule k (PlaneRing k)) (mem : ∀ i j, L i j ∈ S) :
    Forms k 1 ≤ S := by
  intro g hg
  obtain ⟨C,h⟩ := single_trace lin onto 0 g hg
  have e : trace C L 0 = g := by simpa using h 0
  rw [← e]
  exact S.sub_mem (S.sum_mem (fun j _ => S.smul_mem _ (mem _ j)))
    (S.sum_mem (fun j _ => S.smul_mem _ (mem _ j)))

theorem quadratic_span (S : Submodule k (PlaneRing k))
    (mem : ∀ i j d, matrix (cof L i) j d ∈ S) : Forms k 2 ≤ S := by
  have product (g : PlaneRing k) (hg : g ∈ Forms k 1) (b : Fin 3) (d : Fin 4) :
      g * L b d ∈ S := by
    obtain ⟨C,h⟩ := single_trace lin onto b g hg
    have e : contraction C (cof L) d = g * L b d := by
      rw [contraction_cof]
      simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← e]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (mem i j d)
  rw [show (2:ℕ) = 1+1 from rfl,← forms_product]
  apply Submodule.mul_le.mpr
  intro g hg y hy
  exact linear_span lin onto (S.comap (LinearMap.mulLeft k g)) (product g hg) hy

end Net

namespace Recovered
variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    (h : Recovered f V L w x a z)
include h

theorem mixed_upper (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L) :
    finrank k (LinearMap.ker (Net.tangentEquations lin)) ≤ 3 := by
  by_contra! large
  let S := LinearMap.ker (Net.tangentEquations lin)
  have size : 4 ≤ finrank k S := large
  obtain ⟨y,iy⟩ := exists_linearIndependent_of_le_finrank size
  let C := S.subtype ∘ y
  have ind : LinearIndependent k C := iy.map' S.subtype S.ker_subtype
  have sym (t i) : Net.trace (C t) L i = 0 :=
    congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp (y t).property) i)
  choose D e using fun t => h.correct o (C t) (sym t)
  let B := fun i => Net.form (C i) (D i)
  have alt (i) : alternating (B i) := ⟨Net.form_alt _ _,Net.form_skew _ _⟩
  have vanish (i) : hit w x (B i) = 0 := h.corrected_hit _ _ (e i)
  obtain ⟨b,nb,bad⟩ := SkewCone.singular_member B alt
  let N := ∑ i, b i • B i
  have sk : alternating N := by
    constructor
    · intro i
      simp only [N,Matrix.sum_apply,Matrix.smul_apply]
      exact Finset.sum_eq_zero fun j _ => by rw [(alt j).1,smul_zero]
    · intro i j
      simp only [N,Matrix.sum_apply,Matrix.smul_apply,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [(alt t).2 i j,smul_neg]
  have zero : hit w x N = 0 := by
    simp only [N,map_sum,map_smul,vanish,smul_zero,Finset.sum_const_zero]
  have nz : N ≠ 0 := by
    intro eq
    apply nb
    refine funext (Fintype.linearIndependent_iff.mp ind b ?_)
    funext i j
    have eval := congrArg (fun M : GenusTwelve.Form k => M (Fin.castAdd 4 i) (Fin.natAdd 3 j)) eq
    simpa only [N,B,Matrix.sum_apply,Matrix.smul_apply,Net.form_mixed,Matrix.zero_apply,
      Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using eval
  obtain ⟨t,nt⟩ := h.surviving_pivots o N sk nz zero
  exact nt (bad t)

theorem mixed_onto (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L) :
    Function.Surjective (Net.tangentEquations lin) := by
  have rank := (Net.tangentEquations lin).finrank_range_add_finrank_ker
  have d : finrank k (Mixed k) = 12 := by
    change finrank k (Fin 3 → Fin 4 → k) = 12
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun]
  have dim : finrank k (Forms k 1) = 3 := by
    rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have target : finrank k (Fin 3 → Forms k 1) = 9 := by
    rw [Module.finrank_pi_fintype]
    simp [dim]
  have lo := Net.mixed_rank lin
  have hi := h.mixed_upper o lin
  rw [d] at rank
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [target]
  omega

omit h in
private theorem next_layer (T : Submodule k R) (n : ℕ)
    (prev : orderSpace V ρ (n+1) ≤ T) (lead : Forms k n ≤ f.leading (V ⊓ T) n) :
    orderSpace V ρ n ≤ T := by
  intro u hu
  obtain ⟨y,hy,eq⟩ := lead (show f.lead n u ∈ Forms k n from f.lead_homogeneous n u)
  have yu : u-y ∈ orderSpace V ρ n :=
    Submodule.sub_mem _ hu ⟨hy.1.1,hy.2⟩
  have higher : u-y ∈ orderSpace V ρ (n+1) :=
    ⟨yu.1,(f.lead_eq_zero_iff yu.2).mp (by rw [map_sub,eq,sub_self])⟩
  simpa only [sub_add_cancel] using T.add_mem (prev higher) hy.1.2

theorem generates (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L)
    (T : Submodule k R) (mw : w ∈ T) (mx : ∀ i j, x i j ∈ T)
    (ma : ∀ i j d, matrix (a i) j d ∈ T) (mz : ∀ i, z i ∈ T) :
    V ≤ T := by
  have onto := h.mixed_onto o lin
  have three : orderSpace V ρ 3 ≤ T := by
    rw [← h.gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mz i
  have two : orderSpace V ρ 2 ≤ T := by
    refine next_layer (f := f) T 2 three (Net.quadratic_span lin onto _ ?_)
    intro i j d
    have mem := matrix_mem (h.quadratic i) j d
    refine ⟨matrix (a i) j d,⟨⟨mem.1,ma i j d⟩,mem.2⟩,?_⟩
    rw [map_matrix,h.ea]
  have one : orderSpace V ρ 1 ≤ T := by
    refine next_layer (f := f) T 1 two (Net.linear_span lin onto _ ?_)
    intro i j
    exact ⟨x i j,⟨⟨(h.tangent i j).1,mx i j⟩,(h.tangent i j).2⟩,h.ex i j⟩
  intro u hu
  have normalized : ρ w = 1 := by
    apply MvPolynomial.C_injective (Fin 3) k
    rw [map_one]
    exact h.ew
  have rest : u - ρ u • w ∈ orderSpace V ρ 1 := by
    refine ⟨V.sub_mem hu (V.smul_mem _ h.constant),?_⟩
    change u - ρ u • w ∈ (RingHom.ker ρ : Ideal R) ^ 1
    rw [pow_one]
    change ρ (u - ρ u • w) = 0
    rw [map_sub,map_smul,normalized,smul_eq_mul,mul_one,sub_self]
  simpa only [sub_add_cancel] using T.add_mem (one rest) (T.smul_mem (ρ u) mw)

end Recovered
end FanoThreefolds.PanelE.GenusTwelveRecognition
