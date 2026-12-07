import Mathlib.RingTheory.Idempotents
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

section
open scoped BigOperators

namespace FanoThreefolds.PanelB.Pentagon

/-- A finite partition of unity by nonzero orthogonal components generates a
split algebra over the original field. The scalar factors are recovered by
multiplication with each component. -/
noncomputable def splitOfOrthogonalGenerators {k A ι : Type*}
    [Field k] [CommRing A] [Algebra k A] [Fintype ι]
    (e : ι → A) (orth : Pairwise (fun i j => e i * e j = 0))
    (total : ∑ i,e i = 1) (nonzero : ∀ i,e i ≠ 0)
    (gen : Algebra.adjoin k (Set.range e) = ⊤) : (ι → k) ≃ₐ[k] A := by
  classical
  have idem (i : ι) : e i * e i = e i := by
    calc
      e i * e i = ∑ j,e j * e i := by
        symm
        exact Finset.sum_eq_single i (fun j _ hj => orth hj) (fun h => (h (Finset.mem_univ i)).elim)
      _ = _ := by rw [← Finset.sum_mul,total,one_mul]
  let T := Fintype.linearCombination k e
  have component (v : ι → k) (i : ι) : T v * e i = v i • e i := by
    rw [show T v = ∑ j,v j • e j from rfl, Finset.sum_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [smul_mul_assoc,orth hj])
      (fun h => (h (Finset.mem_univ i)).elim),smul_mul_assoc,idem]
  let phi : (ι → k) →ₐ[k] A := AlgHom.ofLinearMap T (by
    change ∑ i,(1 : k) • e i = 1
    simpa using total) (by
      intro v w
      change (∑ i,(v i * w i) • e i) = T v * ∑ i,w i • e i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul_comm,component,smul_smul,mul_comm (v i)])
  have basisValue (i : ι) : phi (Pi.single i 1) = e i := by
    change T (Pi.single i 1) = e i
    rw [show T = Fintype.linearCombination k e from rfl, Fintype.linearCombination_apply_single,one_smul]
  apply AlgEquiv.ofBijective phi
  constructor
  · intro v w same
    funext i
    have c := congrArg (fun a : A => a * e i) same
    change T v * e i = T w * e i at c
    rw [component,component] at c
    exact (smul_left_injective k (nonzero i)) c
  · intro a
    have cover : (⊤ : Subalgebra k A) ≤ phi.range := by
      rw [← gen]
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact ⟨Pi.single i 1,basisValue i⟩
    exact cover (show a ∈ (⊤ : Subalgebra k A) from trivial)

end FanoThreefolds.PanelB.Pentagon
end

section
open scoped BigOperators
namespace FanoThreefolds.PanelB.Pentagon

/-- The five degree-two edge functions on the hyperplane slice. -/
def edge {A : Type*} [Mul A] (x : Fin 5 → A) : Fin 5 → A :=
  ![x 0 * x 1, x 1 * x 2, x 2 * x 3, x 3 * x 4, x 4 * x 0]

/-- Normalize the seventh projection coordinate to one. The five equations below
recover every affine edge coordinate from the adjacent quadratic monomials. -/
theorem coordinates_from_edges {A : Type*} [CommRing A]
    (x : Fin 5 → A) (nonadjacent : ∀ i : Fin 5,x i * x (i+2) = 0)
    (sum : x 0 + x 1 + x 2 + x 3 + x 4 = 0)
    (weight : x 1 + 2*x 2 + 3*x 3 + 4*x 4 = 1) :
    x 0 = 4*edge x 4+edge x 0 ∧ x 1 = -edge x 0+edge x 1 ∧
    x 2 = -edge x 1+edge x 2 ∧ x 3 = -edge x 2+edge x 3 ∧ x 4 = -edge x 3-4*edge x 4 := by
  have z0 : x 0*x 2 = 0 := nonadjacent 0
  have z1 : x 1*x 3 = 0 := nonadjacent 1
  have z2 : x 2*x 4 = 0 := nonadjacent 2
  have z3 : x 3*x 0 = 0 := nonadjacent 3
  have z4 : x 4*x 1 = 0 := nonadjacent 4
  dsimp [edge]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination -(x 0)*weight + 2*z0 + 3*z3
  · linear_combination -(x 1)*weight + x 1*sum + 2*z1 + 3*z4
  · linear_combination -(x 2)*weight + 2*x 2*sum - 2*z0 + 2*z2
  · linear_combination -(x 3)*weight + 3*x 3*sum - 3*z3 - 2*z1
  · linear_combination -(x 4)*weight + 4*x 4*sum - 3*z4 - 2*z2

def piece {A : Type*} [CommRing A] (x : Fin 5 → A) (i : Fin 5) : A :=
  if i = 4 then -16 * edge x i else -edge x i

theorem pieces_sum_one {A : Type*} [CommRing A]
    (x : Fin 5 → A) (nonadjacent : ∀ i : Fin 5,x i * x (i+2) = 0)
    (sum : x 0 + x 1 + x 2 + x 3 + x 4 = 0)
    (weight : x 1 + 2*x 2 + 3*x 3 + 4*x 4 = 1) :
    ∑ i,piece x i = 1 := by
  obtain ⟨_,e1,e2,e3,e4⟩ := coordinates_from_edges x nonadjacent sum weight
  simp [Fin.sum_univ_succ,piece]
  linear_combination weight - e1 - 2*e2 - 3*e3 - 4*e4

/-- Distinct adjacent products have a forbidden pair among their four factors. -/
theorem edges_orthogonal {A : Type*} [CommRing A] (x : Fin 5 → A)
    (nonadjacent : ∀ i : Fin 5,x i * x (i+2) = 0) :
    Pairwise (fun i j => edge x i * edge x j = 0) := by
  let y := fun i : Fin 5 => x (i+1)
  have expression (i) : edge x i = x i*y i := by fin_cases i <;> rfl
  have adj : ∀ i j : Fin 5,i ≠ j → (i+2=j ∨ j+2=i) ∨
      (i+2=j+1 ∨ j+1+2=i) ∨ (i+1+2=j ∨ j+2=i+1) ∨
      (i+1+2=j+1 ∨ j+1+2=i+1) := by decide
  have hit {a b : Fin 5} (h : a+2=b ∨ b+2=a) : x a*x b=0 := by
    rcases h with rfl | rfl
    · exact nonadjacent _
    · rw [mul_comm]; exact nonadjacent _
  intro i j hij
  rw [expression,expression]
  rcases adj i j hij with h | h | h | h
  · linear_combination y i * y j * hit h
  · change x i * y i * (x j * x (j+1)) = 0
    linear_combination y i * x j * hit h
  · change x i * x (i+1) * (x j * y j) = 0
    linear_combination x i * y j * hit h
  · change x i * x (i+1) * (x j * x (j+1)) = 0
    linear_combination x i * x j * hit h

theorem pieces_orthogonal {A : Type*} [CommRing A] (x : Fin 5 → A)
    (nonadjacent : ∀ i : Fin 5,x i * x (i+2) = 0) :
    Pairwise (fun i j => piece x i * piece x j = 0) := by
  intro i j hij
  have z := edges_orthogonal x nonadjacent hij
  change edge x i * edge x j = 0 at z
  unfold piece
  split <;> split <;> first
    | linear_combination 256*z
    | linear_combination 16*z
    | linear_combination z

end FanoThreefolds.PanelB.Pentagon
end

section
open MvPolynomial
open scoped BigOperators
namespace FanoThreefolds.PanelB.Pentagon
noncomputable section
variable (k : Type*) [Field k] [CharZero k]

/-- Five Plücker equations followed by the two normalizing linear equations. -/
def sliceEquation : Fin 7 → MvPolynomial (Fin 5) k :=
  ![X 0*X 2,X 1*X 3,X 2*X 4,X 3*X 0,X 4*X 1,
    X 0+X 1+X 2+X 3+X 4, X 1+2*X 2+3*X 3+4*X 4-1]

abbrev sliceIdeal := Ideal.span (Set.range (sliceEquation k))
abbrev SliceAlgebra := MvPolynomial (Fin 5) k ⧸ sliceIdeal k
def residue (i : Fin 5) : SliceAlgebra k := Ideal.Quotient.mk (sliceIdeal k) (X i)

def vertex : Fin 5 → Fin 5 → k :=
  ![![-1,1,0,0,0],![0,-1,1,0,0],![0,0,-1,1,0],![0,0,0,-1,1],![-1/4,0,0,0,1/4]]

theorem equation_at_vertex (i : Fin 5) (j : Fin 7) :
    aeval (vertex k i) (sliceEquation k j) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [vertex,sliceEquation]

def vertexEvaluation (i : Fin 5) : SliceAlgebra k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (sliceIdeal k) (aeval (vertex k i)) (by
    have le : sliceIdeal k ≤ RingHom.ker (aeval (vertex k i) : MvPolynomial (Fin 5) k →ₐ[k] k).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact equation_at_vertex k i j
    exact fun _ hf => le hf)

private theorem vanishes (j : Fin 7) : Ideal.Quotient.mk (sliceIdeal k) (sliceEquation k j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))

theorem residue_nonadjacent (i : Fin 5) : residue k i * residue k (i+2) = 0 := by
  fin_cases i
  all_goals first
    | simpa [residue,sliceEquation] using vanishes k 0
    | simpa [residue,sliceEquation] using vanishes k 1
    | simpa [residue,sliceEquation] using vanishes k 2
    | simpa [residue,sliceEquation] using vanishes k 3
    | simpa [residue,sliceEquation] using vanishes k 4

theorem residue_total : residue k 0 + residue k 1 + residue k 2 + residue k 3 + residue k 4 = 0 := by
  simpa [sliceEquation,residue] using vanishes k 5

theorem residue_weight : residue k 1 + 2*residue k 2 + 3*residue k 3 + 4*residue k 4 = 1 := by
  apply sub_eq_zero.mp
  simpa [sliceEquation,residue,map_ofNat] using vanishes k 6

private theorem piece_nonzero (i : Fin 5) : piece (residue k) i ≠ 0 := by
  have e : vertexEvaluation k i (piece (residue k) i) = 1 := by
    fin_cases i <;> norm_num [vertexEvaluation,piece,edge,residue,vertex,map_ofNat]
  intro h
  rw [h,map_zero] at e
  exact zero_ne_one e

theorem residue_generate : Algebra.adjoin k (Set.range (residue k)) = ⊤ := by
  let q := Ideal.Quotient.mkₐ k (sliceIdeal k)
  change Algebra.adjoin k (Set.range (q ∘ (X : Fin 5 → MvPolynomial (Fin 5) k))) = ⊤
  rw [Set.range_comp,Algebra.adjoin_image,MvPolynomial.adjoin_range_X,Algebra.map_top]
  apply top_unique
  intro y _
  exact Ideal.Quotient.mk_surjective y

private theorem pieces_generate : Algebra.adjoin k (Set.range (piece (residue k))) = ⊤ := by
  let x := residue k
  let B := Algebra.adjoin k (Set.range (piece x))
  have p (i : Fin 5) : piece x i ∈ B := Algebra.subset_adjoin (Set.mem_range_self i)
  have adj (i : Fin 5) : edge x i ∈ B := by
    by_cases hi : i = 4
    · subst i
      have scale : piece x 4 = (-16 : k) • edge x 4 := by
        calc
          piece x 4 = algebraMap k (SliceAlgebra k) (-16 : k) * edge x 4 := by simp [piece,map_ofNat]
          _ = (-16 : k) • edge x 4 := (Algebra.smul_def (-16 : k) (edge x 4)).symm
      have q := B.smul_mem (p 4) ((-16 : k)⁻¹)
      rw [scale,smul_smul,inv_mul_cancel₀ (by norm_num : (-16 : k) ≠ 0),one_smul] at q
      exact q
    · simpa [piece,hi] using B.neg_mem (p i)
  obtain ⟨e0,e1,e2,e3,e4⟩ := coordinates_from_edges x (residue_nonadjacent k)
    (residue_total k) (residue_weight k)
  apply top_unique
  rw [← residue_generate k]
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  change x i ∈ B
  fin_cases i
  · change x 0 ∈ B
    rw [e0]
    exact B.add_mem (B.mul_mem (by norm_num) (adj 4)) (adj 0)
  · change x 1 ∈ B
    rw [e1]
    exact B.add_mem (B.neg_mem (adj 0)) (adj 1)
  · change x 2 ∈ B
    rw [e2]
    exact B.add_mem (B.neg_mem (adj 1)) (adj 2)
  · change x 3 ∈ B
    rw [e3]
    exact B.add_mem (B.neg_mem (adj 2)) (adj 3)
  · change x 4 ∈ B
    rw [e4]
    exact B.sub_mem (B.neg_mem (adj 3)) (B.mul_mem (by norm_num) (adj 4))

/-- The normalized pentagon slice has the split coordinate algebra of five
ordinary points, retaining nilpotents throughout the calculation. -/
def splitSlice : SliceAlgebra k ≃ₐ[k] (Fin 5 → k) :=
  (splitOfOrthogonalGenerators (piece (residue k)) (pieces_orthogonal _ (residue_nonadjacent k))
    (pieces_sum_one _ (residue_nonadjacent k) (residue_total k) (residue_weight k))
    (piece_nonzero k) (pieces_generate k)).symm
end
end FanoThreefolds.PanelB.Pentagon
end
