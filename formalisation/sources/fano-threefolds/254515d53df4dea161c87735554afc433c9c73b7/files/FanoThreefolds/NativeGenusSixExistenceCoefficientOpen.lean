import FanoThreefolds.NativeGenusSixExistenceModel
import FanoThreefolds.NativeGenusSixConstructionOrdinaryPlane
import FanoThreefolds.NativeGenusSixConstructionPlaneDirections
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {n : ℕ} {K : Type u} [Field K]

theorem card_quadIndex : Fintype.card QuadIndex = 66 := by
  let e : QuadIndex ≃ (Σ j : Fin 11, Fin (j.val + 1)) :=
    { toFun := fun t => ⟨t.val.2, t.val.1.val, Nat.lt_succ_of_le t.property⟩
      invFun := fun t => ⟨(⟨t.2.val, Nat.lt_of_lt_of_le t.2.isLt
        (Nat.succ_le_of_lt t.1.isLt)⟩, t.1), Nat.le_of_lt_succ t.2.isLt⟩
      left_inv := by rintro ⟨⟨i,j⟩, h⟩; rfl
      right_inv := by rintro ⟨j,i⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide

theorem card_index (n : ℕ) : Fintype.card (Index n) = 3 * n + 66 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_quadIndex]

theorem row_coefficient (a : Index n → K) (column : Fin n → Fin 11)
    (inj : Function.Injective column) (i : Fin 3) (j : Fin n) :
    (rows a column i).val.coeff (Finsupp.single (column j) 1) = a (.inl (i,j)) := by
  classical
  change (∑ t : Fin n, C (a (.inl (i,t))) * X (column t)).coeff _ = _
  rw [coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro t _ ht
    have ne : column t ≠ column j := fun h => ht (inj h)
    simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), ne, ne.symm]
  · simp

theorem special_vertex_zero (a : Index 10 → K) (i : Fin 3) :
    (rows a Fin.succ i).val.coeff (Finsupp.single 0 1) = 0 := by
  change (∑ t : Fin 10, C (a (.inl (i,t))) * X t.succ).coeff _ = _
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun t _ => by
    simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]

def vertexSquare : QuadIndex := ⟨(0,0), le_rfl⟩

private theorem vertex_square_term (t : QuadIndex) (c : K) :
    (C c * (X t.val.1 * X t.val.2) : MvPolynomial (Fin 11) K).coeff
      (Finsupp.single (0 : Fin 11) 2) = if t = vertexSquare then c else 0 := by
  rw [coeff_C_mul]
  by_cases ht : t = vertexSquare
  · subst t
    rw [if_pos rfl]
    change c * (X (R := K) (0 : Fin 11) * X 0).coeff (Finsupp.single 0 2) = c
    rw [← pow_two, coeff_single_X_pow]
    simp
  · rw [if_neg ht]
    by_cases h : t.val.1 = 0
    · have ne : t.val.2 ≠ 0 := fun h' => ht (Subtype.ext (Prod.ext h h'))
      rw [mul_comm (X (R := K) t.val.1) (X t.val.2), coeff_X_mul']
      simp [Finsupp.mem_support_iff, Finsupp.single_apply, ne, ne.symm]
    · rw [coeff_X_mul']
      simp [Finsupp.mem_support_iff, Finsupp.single_apply, h, Ne.symm h]

theorem quadric_vertex_square (a : Index n → K) :
    (quadric a).val.coeff (Finsupp.single 0 2) = a (.inr vertexSquare) := by
  simp only [quadric, coeff_sum]
  refine Eq.trans ?_ (Finset.sum_ite_eq_of_mem' Finset.univ vertexSquare
    (fun t => a (.inr t)) (Finset.mem_univ _))
  refine Finset.sum_congr rfl ?_
  intro t _
  exact vertex_square_term t (a (.inr t))

def rowMinor (k : Type u) [Field k] (e : Fin 3 ↪ Fin n) : MvPolynomial (Index n) k :=
  (Matrix.of fun i j : Fin 3 => (X (.inl (i,e j)) : MvPolynomial (Index n) k)).det

theorem rowMinor_ne_zero (k : Type u) [Field k] (e : Fin 3 ↪ Fin n) :
    rowMinor k e ≠ 0 := by
  let a : Index n → k := Sum.elim (fun t => if e t.1 = t.2 then 1 else 0) (fun _ => 0)
  have identity : eval a (rowMinor k e) = 1 := by
    rw [rowMinor, RingHom.map_det]
    have h : (eval a).mapMatrix
        (Matrix.of fun i j : Fin 3 => (X (.inl (i,e j)) : MvPolynomial (Index n) k)) =
        (1 : Matrix (Fin 3) (Fin 3) k) := by
      ext i j
      simp [a, Matrix.one_apply]
    rw [h, Matrix.det_one]
  exact fun zero => one_ne_zero (identity.symm.trans (by rw [zero, map_zero]))

/-- Work on one fixed maximal minor and one chosen nonzero vertex coordinate. -/
def controlPolynomial (k : Type u) [Field k] (e : Fin 3 ↪ Fin n) (t : Index n) :
    MvPolynomial (Index n) k := rowMinor k e * X t

def controlOpen (k : Type u) [Field k] (e : Fin 3 ↪ Fin n) (t : Index n) :
    (Space k n).Opens := PrimeSpectrum.basicOpen (controlPolynomial k e t)

def ordinaryControl (k : Type u) [Field k] : (Space k 11).Opens :=
  controlOpen k (Fin.castLEEmb (by decide : 3 ≤ 11)) (.inl (0,0))

def specialControl (k : Type u) [Field k] : (Space k 10).Opens :=
  controlOpen k (Fin.castLEEmb (by decide : 3 ≤ 10)) (.inr vertexSquare)

theorem coefficientPoint_mem_basicOpen (k : Type u) [Field k] [Algebra k K]
    (a : Index n → K) (r : MvPolynomial (Index n) k) :
    coefficientPoint k a (IsLocalRing.closedPoint K) ∈
      (PrimeSpectrum.basicOpen r : (Space k n).Opens) ↔ eval₂Hom (algebraMap k K) a r ≠ 0 := by
  let φ := eval₂Hom (algebraMap k K) a
  change r ∉ (PrimeSpectrum.comap φ (IsLocalRing.closedPoint K)).asIdeal ↔ _
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change ¬ φ r ∈ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_ne_zero]

theorem rows_of_control (k : Type u) [Field k] [Algebra k K] (a : Index n → K)
    (column : Fin n → Fin 11) (inj : Function.Injective column)
    (e : Fin 3 ↪ Fin n) (t : Index n)
    (mem : coefficientPoint k a (IsLocalRing.closedPoint K) ∈ controlOpen k e t) :
    LinearIndependent K (rows a column) ∧ a t ≠ 0 := by
  classical
  have h := (coefficientPoint_mem_basicOpen k a (controlPolynomial k e t)).mp mem
  rw [controlPolynomial, map_mul, eval₂Hom_X', mul_ne_zero_iff] at h
  refine ⟨?_, h.2⟩
  let L := rows a column
  let M := Matrix.of fun i j : Fin 3 => (L i).val.coeff (Finsupp.single (column (e j)) 1)
  have pin : eval₂Hom (algebraMap k K) a (rowMinor k e) = M.det := by
    rw [rowMinor, RingHom.map_det]
    congr 1
    ext i j
    simp [M, L, row_coefficient a column inj]
  have nz : M.det ≠ 0 := pin ▸ h.1
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have vanish : Matrix.vecMul c M = 0 := by
    funext j
    have v := congrArg (fun P : polyGrading K 10 1 =>
      P.val.coeff (Finsupp.single (column (e j)) 1)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero] at v
    simpa [M, L, Matrix.vecMul, dotProduct] using v
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero nz vanish)

theorem ordinary_of_mem (k : Type u) [Field k] [Algebra k K] (a : Index 11 → K)
    (mem : coefficientPoint k a (IsLocalRing.closedPoint K) ∈ ordinaryControl k) :
    let L := rows a id
    LinearIndependent K L ∧ (∃ i, (L i).val.coeff (Finsupp.single 0 1) ≠ 0) ∧
      Vertex.point K ∉ (linearIdeal L).support := by
  intro L
  obtain ⟨ind, nz⟩ := rows_of_control k a id Function.injective_id
    (Fin.castLEEmb (by decide : 3 ≤ 11)) (.inl (0,0)) mem
  have pivot : (L 0).val.coeff (Finsupp.single 0 1) ≠ 0 :=
    (row_coefficient a id Function.injective_id 0 0).trans_ne nz
  refine ⟨ind, ⟨0, pivot⟩, ?_⟩
  intro onPlane
  have le : PanelG.RegularCut.equationIdeal (L 0) ≤ linearIdeal L :=
    le_iSup (fun i => PanelG.RegularCut.equationIdeal (L i)) 0
  exact pivot (vertexCoefficient_eq_zero_of_mem (L 0)
    (Scheme.IdealSheafData.support_antitone le onPlane))

theorem special_of_mem (k : Type u) [Field k] [Algebra k K] (a : Index 10 → K)
    (mem : coefficientPoint k a (IsLocalRing.closedPoint K) ∈ specialControl k) :
    let L := rows a Fin.succ
    LinearIndependent K L ∧ (∀ i, (L i).val.coeff (Finsupp.single 0 1) = 0) ∧
      Vertex.point K ∈ (linearIdeal L).support ∧
      (quadric a).val.coeff (Finsupp.single 0 2) ≠ 0 := by
  intro L
  have inj : Function.Injective (Fin.succ : Fin 10 → Fin 11) := by
    intro i j h
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  obtain ⟨ind, nz⟩ := rows_of_control k a Fin.succ inj
    (Fin.castLEEmb (by decide : 3 ≤ 10)) (.inr vertexSquare) mem
  refine ⟨ind, special_vertex_zero a, ?_, (quadric_vertex_square a).trans_ne nz⟩
  by_contra missing
  obtain ⟨i, hi⟩ := Ordinary.exists_pivot_of_vertex_not_mem L missing
  exact hi (special_vertex_zero a i)

/-- Over the original infinite field, the common dense chart open can be
intersected with the required determinant and vertex conditions simultaneously. -/
theorem exists_controlled_tuple (k : Type u) [Field k] [Infinite k]
    (U : (Space k n).Opens) (dense : Dense (U : Set (Space k n)))
    (e : Fin 3 ↪ Fin n) (t : Index n) :
    ∃ a : Index n → k, coefficientPoint k a (IsLocalRing.closedPoint k) ∈ U ⊓ controlOpen k e t := by
  classical
  obtain ⟨x, hx⟩ := dense.nonempty
  obtain ⟨_, ⟨q, rfl⟩, hq, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  have nq : q ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen 0 x).mp hq (Ideal.zero_mem _)
  let p := controlPolynomial k e t
  have np : p ≠ 0 := mul_ne_zero (rowMinor_ne_zero k e) (X_ne_zero t)
  have hit : ∃ a : Index n → k, eval a (q * p) ≠ 0 := by
    by_contra! all
    exact (mul_ne_zero nq np) (MvPolynomial.funext fun a => by simpa only [map_zero] using all a)
  obtain ⟨a, ha⟩ := hit
  rw [map_mul, mul_ne_zero_iff] at ha
  exact ⟨a, sub ((coefficientPoint_mem_basicOpen k a q).mpr ha.1),
    (coefficientPoint_mem_basicOpen k a p).mpr ha.2⟩

theorem exists_both_controlled_tuples (k : Type u) [Field k] [Infinite k]
    (U : (Space k 11).Opens) (V : (Space k 10).Opens)
    (hu : Dense (U : Set (Space k 11))) (hv : Dense (V : Set (Space k 10))) :
    (∃ a : Index 11 → k, coefficientPoint k a (IsLocalRing.closedPoint k) ∈ U ⊓ ordinaryControl k) ∧
    (∃ b : Index 10 → k, coefficientPoint k b (IsLocalRing.closedPoint k) ∈ V ⊓ specialControl k) :=
  ⟨exists_controlled_tuple k U hu (Fin.castLEEmb (by decide : 3 ≤ 11)) (.inl (0,0)),
    exists_controlled_tuple k V hv (Fin.castLEEmb (by decide : 3 ≤ 10)) (.inr vertexSquare)⟩

end
end FanoThreefolds.PanelE.GenusSix.Existence
