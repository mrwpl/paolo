import FanoThreefolds.NativeGenusSixRecognitionCubicProducts
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The kernel of contraction by the three coordinates has dimension at
least two. An independent triple in the kernel is the signed minor vector
of the coordinate row and the skew part of its derivative matrix. -/

open Module MvPolynomial
open scoped Pointwise

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

/-- The order of the minors fixes both syzygy signs. -/
def signedMinors {R : Type v} [CommRing R] (A B : Fin 3 → R) : Fin 3 → R :=
  ![A 1 * B 2 - A 2 * B 1, A 2 * B 0 - A 0 * B 2, A 0 * B 1 - A 1 * B 0]

theorem signedMinors_left {R : Type v} [CommRing R] (A B : Fin 3 → R) :
    ∑ i, A i * signedMinors A B i = 0 := by
  simp [Fin.sum_univ_three,signedMinors]
  ring

theorem signedMinors_right {R : Type v} [CommRing R] (A B : Fin 3 → R) :
    ∑ i, B i * signedMinors A B i = 0 := by
  simp [Fin.sum_univ_three,signedMinors]
  ring

variable {k : Type u} [Field k]

abbrev Ternary (k : Type u) [Field k] := Fin 3 → PlaneRing k

/-- Either the first row is a coordinate frame or the two rows are
the consecutive binary relations on the three binary squares. -/
def RowPosition (A B : Ternary k) : Prop :=
  LinearIndependent k A ∨
    ∃ l ∈ Forms k 1, ∃ m ∈ Forms k 1, l ≠ 0 ∧ m ∉ Submodule.span k {l} ∧
      A = ![m,-l,0] ∧ B = ![0,m,-l]

structure MinorRows (W : Submodule k (PlaneRing k)) (A B : Ternary k) : Prop where
  left : ∀ i, A i ∈ Forms k 1
  right : ∀ i, B i ∈ Forms k 1
  entries : ∀ i, signedMinors A B i ∈ W
  independent : LinearIndependent k (signedMinors A B)
  position : RowPosition A B

namespace Ternary

variable {W : Submodule k (PlaneRing k)}

def Relation (W : Submodule k (PlaneRing k)) (s : Ternary k) : Prop :=
  (∀ i, s i ∈ W) ∧ ∑ i, X i * s i = 0

noncomputable abbrev supportSpace (s : Ternary k) := Submodule.span k (Set.range s)

theorem line_dim (k : Type u) [Field k] : finrank k (Forms k 1) = 3 := by
  unfold Forms
  rw [finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

theorem axes_independent (k : Type u) [Field k] :
    LinearIndependent k (fun i : Fin 3 => (X i : PlaneRing k)) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin 3) =
    finrank k (Submodule.span k (Set.range (X : Fin 3 → PlaneRing k)))
  rw [← homogeneousSubmodule_one_eq_span_X,Fintype.card_fin]
  exact (line_dim k).symm

theorem outside {D : Type v} [AddCommGroup D] [Module k D]
    (V U : Submodule k D) [FiniteDimensional k U] (lt : finrank k U < finrank k V) :
    ∃ x ∈ V, x ∉ U := by
  by_contra! h
  exact lt.not_ge (Submodule.finrank_mono (show V ≤ U from fun _ hx => h _ hx))

private noncomputable def contraction (W : Submodule k (PlaneRing k)) :
    (Fin 3 → W) →ₗ[k] PlaneRing k where
  toFun t := ∑ i, X i * (t i).val
  map_add' s t := by simp only [Pi.add_apply,Submodule.coe_add,mul_add,Finset.sum_add_distrib]
  map_smul' c t := by
    simp only [Pi.smul_apply,Submodule.coe_smul,mul_smul_comm,
      RingHom.id_apply,Finset.smul_sum]

theorem two_relations (incl : W ≤ Forms k 2) (dim : finrank k W = 4) :
    ∃ s t : Ternary k, Relation W s ∧ Relation W t ∧ s ≠ 0 ∧
      t ∉ Submodule.span k {s} := by
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [dim]; decide)
  let μ := contraction W
  have bound : LinearMap.range μ ≤ Forms k 3 := by
    rintro _ ⟨t,rfl⟩
    change (∑ i, X i * (t i).val) ∈ Forms k 3
    exact Submodule.sum_mem _ (fun i _ =>
      forms_mul (n := 1) (m := 2) (isHomogeneous_X k i) (incl (t i).property))
  have hi := (Submodule.finrank_mono bound).trans (forms_rank_three k).le
  have eq := μ.finrank_range_add_finrank_ker
  have dim3 : finrank k (Fin 3 → W) = 12 := by
    rw [Module.finrank_pi_fintype]
    simp [dim]
  have low : 2 ≤ finrank k (LinearMap.ker μ) := by omega
  obtain ⟨u,hu,nu⟩ := outside (LinearMap.ker μ) ⊥ (by rw [finrank_bot]; omega)
  have nz : u ≠ 0 := nu
  obtain ⟨v,hv,nv⟩ := outside (LinearMap.ker μ) (Submodule.span k {u})
    (by rw [finrank_span_singleton nz]; omega)
  refine ⟨fun i => (u i).val,fun i => (v i).val,⟨fun i => (u i).property,hu⟩,
    ⟨fun i => (v i).property,hv⟩,?_,?_⟩
  · intro eq
    exact nz (funext fun i => Subtype.ext (congrFun eq i))
  · intro mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    exact nv (Submodule.mem_span_singleton.mpr ⟨c,funext fun i => Subtype.ext (congrFun hc i)⟩)

private theorem skew_formula {s : Ternary k} (quad : ∀ i, s i ∈ Forms k 2)
    (rel : ∑ i, X i * s i = 0) (i : Fin 3) :
    ∑ j : Fin 3, X j * (pderiv j (s i) - pderiv i (s j)) = (3 : k) • s i := by
  have deriv := congrArg (pderiv i : PlaneRing k → PlaneRing k) rel
  have ds : ∑ j : Fin 3, X j * pderiv i (s j) = -s i := by
    apply eq_neg_of_add_eq_zero_right
    simpa only [map_sum,pderiv_mul,pderiv_X,Pi.single_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true,map_zero] using deriv
  have euler := IsHomogeneous.sum_X_mul_pderiv (show (s i).IsHomogeneous 2 from quad i)
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,euler,ds,sub_neg_eq_add,two_smul,
    show (3 : k) = (1 + 1) + 1 by ring,add_smul,add_smul,one_smul]

private theorem scale_second (A B : Ternary k) (c : k) :
    signedMinors A (c • B) = c • signedMinors A B := by
  funext i
  fin_cases i <;> simp [signedMinors,mul_smul_comm,smul_sub]

set_option maxHeartbeats 450000 in
theorem rows_of_independent [CharZero k] (incl : W ≤ Forms k 2)
    {s : Ternary k} (hs : Relation W s) (li : LinearIndependent k s) :
    ∃ A B, MinorRows W A B := by
  let A : Ternary k := fun i => X i
  let d (i j : Fin 3) := pderiv j (s i) - pderiv i (s j)
  let B : Ternary k := ![d 1 2,d 2 0,d 0 1]
  have quad (i) := incl (hs.1 i)
  have hd (i j) : d i j ∈ Forms k 1 :=
    (Forms k 1).sub_mem (IsHomogeneous.pderiv (i := j) (quad i))
      (IsHomogeneous.pderiv (i := i) (quad j))
  have lin (i) : B i ∈ Forms k 1 := by
    fin_cases i
    · exact hd 1 2
    · exact hd 2 0
    · exact hd 0 1
  have eq : signedMinors A B = (3 : k) • s := by
    funext i
    rw [Pi.smul_apply,← skew_formula quad hs.2 i]
    fin_cases i <;> simp [Fin.sum_univ_three,signedMinors,A,B,d] <;> ring
  have exactRows : signedMinors A ((3 : k)⁻¹ • B) = s := by
    rw [scale_second,eq,inv_smul_smul₀ (by norm_num : (3 : k) ≠ 0)]
  refine ⟨A,(3 : k)⁻¹ • B,fun i => isHomogeneous_X k i,
    fun i => (Forms k 1).smul_mem _ (lin i),?_,?_,Or.inl (axes_independent k)⟩
  · rw [exactRows]
    exact hs.1
  · rw [exactRows]
    exact li

end Ternary
end FanoThreefolds.PanelE.GenusSixRecognition
