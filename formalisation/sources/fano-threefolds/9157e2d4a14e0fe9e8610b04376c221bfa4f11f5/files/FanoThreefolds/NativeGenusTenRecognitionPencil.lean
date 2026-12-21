import FanoThreefolds.NativeGenusTenRecognitionSpace

/-! The products of the pencil with the tangent system account for the
whole kernel of restriction in degree two. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open GenusBound.Products

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {V : Submodule k R}

/-- The independence criterion with the first vector fixed. -/
theorem independent_pair {W : Type*} [AddCommGroup W] [Module k W] {x y : W} :
    LinearIndependent k ![x,y] ↔ x ≠ 0 ∧ ∀ a : k, a • x ≠ y := by
  have e : (![x,y] : Fin 2 → W) ∘ Equiv.swap 0 1 = ![y,x] := by
    funext i
    fin_cases i <;> simp
  rw [← linearIndependent_equiv (Equiv.swap (0 : Fin 2) 1),e]
  exact linearIndependent_fin2

namespace Jets

variable (J : Jets V)

/-- The third-order subsystem inside the double-point system. -/
noncomputable def third : Submodule k R := J.U ⊓ LinearMap.ker J.r2

theorem third_dimension : finrank k J.third = 2 := by
  letI := J.finiteU
  let f := J.r2.comp J.U.subtype
  have eq : LinearMap.range f = PlaneForms k 2 := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact J.quad x.property
    intro y hy
    obtain ⟨x,hx,e⟩ := J.onto y hy
    exact ⟨⟨x,hx⟩,e⟩
  have ker : (LinearMap.ker f).map J.U.subtype = J.third := by
    ext x
    constructor
    · rintro ⟨a,h,rfl⟩
      exact ⟨a.property,h⟩
    · rintro ⟨a,h⟩
      exact ⟨⟨x,a⟩,h,rfl⟩
  have dim : finrank k (PlaneForms k 2) = 6 := by
    rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have rank := f.finrank_range_add_finrank_ker
  rw [eq,dim,J.rankU] at rank
  rw [← ker,Submodule.finrank_map_subtype_eq]
  omega

theorem products_finite : Module.Finite k (J.U * J.U : Submodule k R) :=
  Module.Finite.of_fg ((Module.Finite.iff_fg.mp J.finiteU).mul
    (Module.Finite.iff_fg.mp J.finiteU))

noncomputable def residual : Submodule k R := J.U * J.U ⊓ LinearMap.ker J.read2

theorem residual_bound : finrank k J.residual ≤ 15 := by
  let W := J.U * J.U
  letI : Module.Finite k W := J.products_finite
  let f := J.read2.comp W.subtype
  have sq : PlaneForms k 2 * PlaneForms k 2 = PlaneForms k 4 := by
    have h := pow_add (PlaneForms k 1) 2 2
    change PlaneForms k 1 ^ 4 = _ at h
    simpa only [PlaneForms, homogeneousSubmodule_one_pow] using h.symm
  have inc : PlaneForms k 4 ≤ LinearMap.range f := by
    rw [← sq]
    refine Submodule.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨a,ha,rfl⟩ := J.onto x hx
    obtain ⟨b,hb,rfl⟩ := J.onto y hy
    exact ⟨⟨a*b,Submodule.mul_mem_mul ha hb⟩,J.mul2 ha hb⟩
  have ker : (LinearMap.ker f).map W.subtype = J.residual := by
    ext x
    constructor
    · rintro ⟨a,h,rfl⟩
      exact ⟨a.property,h⟩
    · rintro ⟨a,h⟩
      exact ⟨⟨x,a⟩,h,rfl⟩
  have dim : finrank k (PlaneForms k 4) = 15 := by
    rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have low := Submodule.finrank_mono inc
  rw [dim] at low
  have rank := f.finrank_range_add_finrank_ker
  have high : finrank k W ≤ 30 := J.square
  rw [← ker,Submodule.finrank_map_subtype_eq]
  have bound : 15 + finrank k (LinearMap.ker f) ≤ 15 + 15 := by
    calc
      15 + finrank k (LinearMap.ker f) ≤
          finrank k (LinearMap.range f) + finrank k (LinearMap.ker f) :=
        Nat.add_le_add low le_rfl
      _ = finrank k W := rank
      _ ≤ 15 + 15 := high
  exact Nat.le_of_add_le_add_left bound

end Jets

structure Pencil (J : Jets V) where
  s : R
  t : R
  sm : s ∈ J.U
  tm : t ∈ J.U
  sz : J.r2 s = 0
  tz : J.r2 t = 0
  ns : s ≠ 0
  apart : t ∉ Submodule.span k {s}

theorem pencil_exists (J : Jets V) : Nonempty (Pencil J) := by
  obtain ⟨v,h⟩ := exists_linearIndependent_of_le_finrank
    (show 2 ≤ finrank k J.third from J.third_dimension.ge)
  let w := J.third.subtype ∘ v
  have ind : LinearIndependent k w := h.map' J.third.subtype J.third.ker_subtype
  refine ⟨⟨w 0,w 1,(v 0).property.1,(v 1).property.1,
    (v 0).property.2,(v 1).property.2,ind.ne_zero 0,?_⟩⟩
  intro mem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  apply ind.notMem_span 1
  rw [← hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0,by simp,rfl⟩)

namespace Pencil

variable {J : Jets V} (P : Pencil J)

theorem nt : P.t ≠ 0 := fun h => P.apart (h.symm ▸ Submodule.zero_mem _)

theorem sV : P.s ∈ V := J.UV P.sm
theorem tV : P.t ∈ V := J.UV P.tm

theorem independent : LinearIndependent k ![P.s,P.t] :=
  independent_pair.mpr ⟨P.ns,fun c h => P.apart (Submodule.mem_span_singleton.mpr ⟨c,h⟩)⟩

theorem decompose {x : R} (hx : x ∈ J.U) (hz : J.r2 x = 0) :
    ∃ a b : k, a • P.s + b • P.t = x := by
  letI : Module.Finite k J.third := Module.finite_of_finrank_pos
    (by rw [J.third_dimension]; decide)
  have h := finrank_span_eq_card P.independent
  rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at h
  have inc : Submodule.span k ({P.s,P.t} : Set R) ≤ J.third := by
    apply Submodule.span_le.mpr
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hh
    · exact ⟨P.sm,P.sz⟩
    · rw [Set.mem_singleton_iff] at hh
      rw [hh]
      exact ⟨P.tm,P.tz⟩
  have eq := Submodule.eq_of_le_of_finrank_le inc (J.third_dimension.le.trans h.ge)
  apply Submodule.mem_span_pair.mp
  rw [eq]
  exact ⟨hx,hz⟩

noncomputable def combine : (J.U × J.U) →ₗ[k] R where
  toFun a := P.s * a.1.val + P.t * a.2.val
  map_add' := by
    intro a b
    change P.s * (a.1.val + b.1.val) + P.t * (a.2.val + b.2.val) = _
    rw [mul_add,mul_add]
    abel
  map_smul' := by
    intro c a
    change P.s * (c • a.1.val) + P.t * (c • a.2.val) = c • _
    rw [mul_smul_comm,mul_smul_comm,smul_add]

private theorem combine_le : LinearMap.range P.combine ≤ J.residual := by
  rintro _ ⟨⟨x,y⟩,rfl⟩
  change P.s*x.val + P.t*y.val ∈ J.residual
  refine ⟨Submodule.add_mem _ (Submodule.mul_mem_mul P.sm x.property)
    (Submodule.mul_mem_mul P.tm y.property), LinearMap.mem_ker.mpr ?_⟩
  rw [map_add,J.mul2 P.sm x.property,J.mul2 P.tm y.property,P.sz,P.tz,zero_mul,zero_mul,zero_add]

variable [IsDomain R]

private theorem combine_rank (prim : Primitive V) : 15 ≤ finrank k (LinearMap.range P.combine) := by
  letI := J.finiteU
  let b : J.U × J.U := (⟨-P.t,J.U.neg_mem P.tm⟩,⟨P.s,P.sm⟩)
  have bn : b ≠ 0 := fun e => P.ns (congrArg (fun u : J.U × J.U => u.2.val) e)
  have inc : LinearMap.ker P.combine ≤ Submodule.span k {b} := by
    rintro ⟨x,y⟩ h
    have rel : P.s*x.val + P.t*y.val = 0 := LinearMap.mem_ker.mp h
    have e : P.s*(-x.val) = P.t*y.val := by
      rw [mul_neg]
      linear_combination -1 * rel
    have mem := prim.line P.sV P.tV P.ns P.apart (V.neg_mem (J.UV x.property)) (J.UV y.property) e
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    refine Submodule.mem_span_singleton.mpr ⟨c, Prod.ext (Subtype.ext ?_) (Subtype.ext hc)⟩
    change c • (-P.t) = x.val
    apply mul_left_cancel₀ P.ns
    rw [smul_neg,mul_neg,mul_smul_comm,mul_comm P.s,← mul_smul_comm,hc]
    linear_combination -1 * rel
  have dim := Submodule.finrank_mono inc
  rw [finrank_span_singleton bn] at dim
  have rank := P.combine.finrank_range_add_finrank_ker
  rw [finrank_prod,J.rankU] at rank
  omega

/-- Every quadratic in the eight projected sections whose leading quartic
vanishes belongs to the product of the pencil with those eight sections. -/
theorem lift (prim : Primitive V) {x : R} (hx : x ∈ J.U * J.U) (read : J.read2 x = 0) :
    ∃ a ∈ J.U, ∃ b ∈ J.U, x = P.s*a + P.t*b := by
  letI := J.products_finite
  letI : Module.Finite k J.residual := Module.Finite.of_injective
    (Submodule.inclusion (show J.residual ≤ J.U * J.U from inf_le_left))
    (Submodule.inclusion_injective _)
  have eq := Submodule.eq_of_le_of_finrank_le P.combine_le
    (J.residual_bound.trans (P.combine_rank prim))
  obtain ⟨a,ha⟩ := eq.ge (show x ∈ J.residual from ⟨hx,read⟩)
  exact ⟨a.1.val,a.1.property,a.2.val,a.2.property,ha.symm⟩

end Pencil
end FanoThreefolds.PanelE.GenusTenRecognition
