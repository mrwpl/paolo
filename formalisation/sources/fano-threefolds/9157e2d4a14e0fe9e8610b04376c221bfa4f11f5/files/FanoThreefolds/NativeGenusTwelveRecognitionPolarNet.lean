import FanoThreefolds.NativeGenusTwelveRecognitionExteriorDivision

/-! The mixed block of a candidate alternating form must have symmetric
product with the transpose of the tangent matrix. The resulting space
has dimension at least three. The second jets and the absence of a
quadratic relation then determine the remaining skew block. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open Exterior

abbrev Mixed (k : Type u) := Fin 3 → Fin 4 → k

namespace Net
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

def trace (C : Mixed k) (x : Fin 3 → Fin 4 → R) (i : Fin 3) : R :=
  (∑ j, C (nextRow i) j • x (lastRow i) j) - ∑ j, C (lastRow i) j • x (nextRow i) j

def contraction (C : Mixed k) (a : Fin 3 → Fin 6 → R) (d : Fin 4) : R :=
  ∑ i, ∑ j, C i j • matrix (a i) j d

def hodge (D : Fin 6 → k) : Fin 6 → k := ![D 5,-D 4,D 3,D 2,-D 1,D 0]

theorem hodge_hodge (D : Fin 6 → k) : hodge (hodge D) = D := by
  funext i
  fin_cases i <;> simp [hodge]

theorem contraction_cof (C : Mixed k) (x : Fin 3 → Fin 4 → R) (d : Fin 4) :
    contraction C (cof x) d = ∑ i, trace C x i * x i d := by
  simp only [contraction,trace,cof,matrix_wedge,smul_sub,← smul_mul_assoc,
    Finset.sum_sub_distrib,← Finset.sum_mul]
  simp [Fin.sum_univ_three,nextRow,lastRow]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  ring

theorem contraction_rel (C : Mixed k) (a : Fin 3 → Fin 6 → R) (z : Fin 4 → R)
    (ann : ∀ i j, row (a i) z j = 0) : ∑ d, z d * contraction C a d = 0 := by
  simp only [contraction,Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.smul_sum]
  have zero : ∑ d, z d * matrix (a i) j d = 0 := by
    simpa only [row,mul_comm] using ann i j
  rw [zero,smul_zero]

variable {L : Fin 3 → Fin 4 → PlaneRing k} {W : Submodule k (PlaneRing k)}

private theorem trace_mem (lin : LinearMinors W L) (C : Mixed k) (i : Fin 3) :
    trace C L i ∈ Forms k 1 :=
  Submodule.sub_mem _ (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (lin.linear _ _)))
    (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (lin.linear _ _)))

noncomputable def tangentEquations (lin : LinearMinors W L) :
    Mixed k →ₗ[k] Fin 3 → Forms k 1 where
  toFun C i := ⟨trace C L i,trace_mem lin C i⟩
  map_add' C D := by
    funext i
    apply Subtype.ext
    change trace (C+D) L i = trace C L i + trace D L i
    simp only [trace,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' c C := by
    funext i
    apply Subtype.ext
    change trace (c • C) L i = c • trace C L i
    simp only [trace,Pi.smul_apply,smul_sub,Finset.smul_sum,smul_eq_mul,mul_smul]

theorem mixed_rank (lin : LinearMinors W L) :
    3 ≤ finrank k (LinearMap.ker (tangentEquations lin)) := by
  let G := tangentEquations lin
  have rank := G.finrank_range_add_finrank_ker
  have bound : finrank k (LinearMap.range G) ≤ finrank k (Fin 3 → Forms k 1) :=
    Submodule.finrank_le _
  have dim : finrank k (Forms k 1) = 3 := by
    rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  rw [Module.finrank_pi_fintype] at bound
  simp [dim] at bound
  have d : finrank k (Mixed k) = 12 := by
    change finrank k (Fin 3 → Fin 4 → k) = 12
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun]
  rw [d] at rank
  change 3 ≤ finrank k (LinearMap.ker G)
  omega

theorem independent_mixed (lin : LinearMinors W L) :
    ∃ C : Fin 3 → Mixed k, LinearIndependent k C ∧ ∀ t i, trace (C t) L i = 0 := by
  let S := LinearMap.ker (tangentEquations lin)
  obtain ⟨y,h⟩ := exists_linearIndependent_of_le_finrank (mixed_rank lin)
  refine ⟨S.subtype ∘ y,h.map' S.subtype S.ker_subtype,fun t i => ?_⟩
  exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp (y t).property) i)

private theorem test_quadric (z : Fin 4 → R) (free : NoRelation k z 2)
    (c : Fin 4 → Fin 4 → k)
    (h : ∑ i, z i * (∑ j, c i j • z j) = 0)
    (t : Fin 4 → k) : ∑ i, t i * (∑ j, c i j * t j) = 0 := by
  let F : MvPolynomial (Fin 4) k :=
    ∑ i : Fin 4, X i * (∑ j : Fin 4, c i j • X j)
  have lin (i : Fin 4) : (∑ j : Fin 4, c i j • (X j : MvPolynomial (Fin 4) k)) ∈
      homogeneousSubmodule (Fin 4) k 1 :=
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (isHomogeneous_X k _))
  have mem : F ∈ homogeneousSubmodule (Fin 4) k 2 :=
    Submodule.sum_mem _ fun (i : Fin 4) _ => (isHomogeneous_X k i).mul
      (show IsHomogeneous _ 1 from lin i)
  have zero : F = 0 := by
    refine free ⟨F,mem⟩ ?_
    change aeval z F = 0
    simp only [F,map_sum,map_mul,map_smul,aeval_X]
    exact h
  have val := congrArg (aeval (R := k) t) zero
  simpa only [F,map_sum,map_mul,map_smul,aeval_X,map_zero,smul_eq_mul] using val

theorem skew_coefficients (z : Fin 4 → R) (free : NoRelation k z 2)
    (m : Fin 4 → Fin 4 → k) (h : ∑ i, z i * (∑ j, m i j • z j) = 0) :
    matrix (entries m) = m := by
  have test := test_quadric z free m h
  have diag (i) : m i i = 0 := by
    simpa [Pi.single_apply,ite_mul,mul_ite] using test (Pi.single i 1)
  apply lift_matrix m diag
  intro i j
  have e := test (Pi.single i 1 + Pi.single j 1)
  simp only [Pi.add_apply,Pi.single_apply,add_mul,mul_add,
    Finset.sum_add_distrib,mul_ite,ite_mul,mul_zero,zero_mul,one_mul,mul_one] at e
  simp [diag] at e
  first | exact eq_neg_of_add_eq_zero_left e | exact eq_neg_of_add_eq_zero_right e

end Net

namespace Recovered
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [Algebra k R] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} {f : Frame ρ}
    {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
    {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R} (h : Recovered f V L w x a z)
include h

theorem contraction_mem (C : Mixed k) (sym : ∀ i, Net.trace C L i = 0) (d : Fin 4) :
    Net.contraction C a d ∈ orderSpace V ρ 3 := by
  have mem : Net.contraction C a d ∈ orderSpace V ρ 2 :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (matrix_mem (h.quadratic i) j d)
  have van : f.lead 2 (Net.contraction C a d) = 0 := by
    have eq : f.lead 2 (Net.contraction C a d) = Net.contraction C (cof L) d := by
      simp only [Net.contraction,map_sum,map_smul,map_matrix,h.ea]
    rw [eq,Net.contraction_cof]
    simp [sym]
  exact ⟨mem.1,(f.lead_eq_zero_iff mem.2).mp van⟩

theorem correct (o : Orders V ρ) (C : Mixed k) (sym : ∀ i, Net.trace C L i = 0) :
    ∃ D : Fin 6 → k, ∀ i, Net.contraction C a i = ∑ j, matrix (Net.hodge D) i j • z j := by
  have exists_row (i) : ∃ c : Fin 4 → k, Net.contraction C a i = ∑ j, c j • z j := by
    have mem := h.contraction_mem C sym i
    have range : LinearMap.range (Fintype.linearCombination k z) = Submodule.span k (Set.range z) :=
      Fintype.range_linearCombination _ _
    rw [← h.gen,← range] at mem
    obtain ⟨c,hc⟩ := mem
    exact ⟨c,hc.symm.trans (Fintype.linearCombination_apply _ _ _)⟩
  choose m eq using exists_row
  have rel := Net.contraction_rel C a z h.ann
  simp only [eq] at rel
  have em := Net.skew_coefficients z (f.triple_square o h.gen) m rel
  refine ⟨Net.hodge (entries m),fun i => ?_⟩
  rw [Net.hodge_hodge,em,eq]

end Recovered
end FanoThreefolds.PanelE.GenusTwelveRecognition
