import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Plucker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

section
open AlgebraicGeometry CategoryTheory
namespace FanoThreefolds.PanelB.Plucker

abbrev Pair := {p : Fin 5 × Fin 5 // p.1 < p.2}
abbrev Column := Fin 2 ↪ Fin 5

/-- The lexicographic ordering of the ten coordinates in the five quadrics. -/
def pairs : Fin 10 → Pair :=
  ![⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(0,3), by decide⟩, ⟨(0,4), by decide⟩,
    ⟨(1,2), by decide⟩, ⟨(1,3), by decide⟩, ⟨(1,4), by decide⟩, ⟨(2,3), by decide⟩,
    ⟨(2,4), by decide⟩, ⟨(3,4), by decide⟩]

/-- Symmetric coordinates for both orientations; diagonal entries are never used. -/
def pairIndex : Matrix (Fin 5) (Fin 5) (Fin 10) :=
  ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8],
    ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]

def pairsEquiv : Fin 10 ≃ Pair where
  toFun := pairs
  invFun p := pairIndex p.val.1 p.val.2
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a,b⟩, h⟩
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

def column (i j : Fin 5) (h : i ≠ j) : Column where
  toFun := ![i,j]
  inj' := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Ne.symm h]

def plus (i : Fin 10) : Column := column (pairs i).1.1 (pairs i).1.2 (pairs i).2.ne
def minus (i : Fin 10) : Column := column (pairs i).1.2 (pairs i).1.1 (pairs i).2.ne'

@[simp] theorem plus_zero (i : Fin 10) : plus i 0 = (pairs i).val.1 := rfl
@[simp] theorem plus_one (i : Fin 10) : plus i 1 = (pairs i).val.2 := rfl
@[simp] theorem minus_zero (i : Fin 10) : minus i 0 = (pairs i).val.2 := rfl
@[simp] theorem minus_one (i : Fin 10) : minus i 1 = (pairs i).val.1 := rfl

abbrev OrderedPair := {p : Fin 5 × Fin 5 // p.1 ≠ p.2}

def orderedColumn : OrderedPair ≃ Column where
  toFun p := column p.val.1 p.val.2 p.property
  invFun c := ⟨(c 0, c 1), c.injective.ne (by decide)⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv c := by ext a; fin_cases a <;> rfl

def signedOrder : Sum (Fin 10) (Fin 10) → OrderedPair :=
  Sum.elim (fun i => ⟨(pairs i).val, (pairs i).property.ne⟩)
    (fun i => ⟨((pairs i).val.2, (pairs i).val.1), (pairs i).property.ne'⟩)

def signedOrderEquiv : Sum (Fin 10) (Fin 10) ≃ OrderedPair where
  toFun := signedOrder
  invFun p := if p.val.1 < p.val.2 then Sum.inl (pairIndex p.val.1 p.val.2)
    else Sum.inr (pairIndex p.val.1 p.val.2)
  left_inv z := by
    cases z with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a,b⟩, h⟩
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> first | rfl | exact (h rfl).elim

/-- Its inverse computes the sign before applying upstream's arbitrary coordinate enumeration. -/
def signedColumnEquiv : Sum (Fin 10) (Fin 10) ≃ Column :=
  signedOrderEquiv.trans orderedColumn

noncomputable def nativeCoordEquiv : Sum (Fin 10) (Fin 10) ≃ Fin (Grassmannian.pluckerDim 3 5 + 1) :=
  signedColumnEquiv.trans (Grassmannian.pluckerIndexEquiv 3 5)

theorem twenty : Grassmannian.pluckerDim 3 5 = 19 := by
  have h := Fintype.card_congr nativeCoordEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem minus_minor {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 5) R) (i : Fin 10) :
    Grassmannian.plucker M (minus i) = -Grassmannian.plucker M (plus i) := by
  simp only [Grassmannian.plucker, Matrix.det_fin_two, Matrix.submatrix_apply, id_eq,
    plus_zero, plus_one, minus_zero, minus_one]
  ring

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry MvPolynomial
universe u
namespace FanoThreefolds.PanelB.Plucker
variable {R : Type*} [CommRing R]

def entries (p : Fin 10 → R) : Matrix (Fin 5) (Fin 5) R :=
  ![![0, p 0, p 1, p 2, p 3], ![-p 0, 0, p 4, p 5, p 6],
    ![-p 1, -p 4, 0, p 7, p 8], ![-p 2, -p 5, -p 7, 0, p 9],
    ![-p 3, -p 6, -p 8, -p 9, 0]]

def five (p : Fin 10 → R) : Fin 5 → R :=
  ![p 0 * p 7 - p 1 * p 5 + p 2 * p 4, p 0 * p 8 - p 1 * p 6 + p 3 * p 4,
    p 0 * p 9 - p 2 * p 6 + p 3 * p 5, p 1 * p 9 - p 2 * p 8 + p 3 * p 7,
    p 4 * p 9 - p 5 * p 8 + p 6 * p 7]

def normalizedMatrix (p : Fin 10 → R) (t : Fin 10) : Matrix (Fin 2) (Fin 5) R :=
  ![fun v => entries p v (pairs t).val.2, fun v => entries p (pairs t).val.1 v]

def matrixMinors (M : Matrix (Fin 2) (Fin 5) R) : Fin 10 → R :=
  fun t => Grassmannian.plucker M (plus t)

theorem matrixMinors_explicit (M : Matrix (Fin 2) (Fin 5) R) (q : Fin 10) :
    matrixMinors M q = M 0 (pairs q).val.1 * M 1 (pairs q).val.2 -
      M 0 (pairs q).val.2 * M 1 (pairs q).val.1 := by
  simp only [matrixMinors, Grassmannian.plucker, Matrix.det_fin_two, Matrix.submatrix_apply,
    id_eq, plus_zero, plus_one]

theorem five_on_minors (M : Matrix (Fin 2) (Fin 5) R) (a : Fin 5) :
    five (matrixMinors M) a = 0 := by
  fin_cases a <;> simp [five, matrixMinors_explicit, pairs] <;> ring

theorem entries_pair (p : Fin 10 → R) (t : Fin 10) :
    entries p (pairs t).val.1 (pairs t).val.2 = p t := by fin_cases t <;> rfl

theorem entries_self (p : Fin 10 → R) (v : Fin 5) : entries p v v = 0 := by fin_cases v <;> rfl

theorem normalized_pivot (p : Fin 10 → R) (t : Fin 10) (ht : p t = 1) (a b : Fin 2) :
    normalizedMatrix p t a (plus t b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    first | exact (entries_pair p t).trans ht | exact entries_self p _

set_option maxHeartbeats 4000000 in
theorem normalized_minor_mul (p : Fin 10 → R) (t q : Fin 10) (h : ∀ i, five p i = 0) :
    matrixMinors (normalizedMatrix p t) q = p t * p q := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp [five] at h0 h1 h2 h3 h4
  rw [matrixMinors_explicit]
  fin_cases t <;> fin_cases q <;> simp [normalizedMatrix, pairs, entries] <;>
    first | ring1 | linear_combination h0 | linear_combination -h0
          | linear_combination h1 | linear_combination -h1
          | linear_combination h2 | linear_combination -h2
          | linear_combination h3 | linear_combination -h3
          | linear_combination h4 | linear_combination -h4

/-- Over an arbitrary ring the five quadrics reconstruct every normalized minor, also on
nonreduced rings and at every one of the ten projective pivots. -/
theorem normalized_minors (p : Fin 10 → R) (t : Fin 10) (ht : p t = 1)
    (h : ∀ i, five p i = 0) : matrixMinors (normalizedMatrix p t) = p := by
  funext q
  rw [normalized_minor_mul _ _ _ h, ht, one_mul]

def pivotCoords (p : Fin 10 → R) (t : Fin 10) :
    Grassmannian.ChartIndex.{u} (k := 3) (n := 5) (plus t) → R :=
  fun a => normalizedMatrix p t a.down.2 a.down.1.val

theorem chartMatrix_recovered (p : Fin 10 → R) (t : Fin 10) (ht : p t = 1) :
    Grassmannian.chartMatrix (k := 3) (n := 5) (plus t) (pivotCoords.{u} p t) = normalizedMatrix p t := by
  ext a b
  by_cases hb : b ∈ Set.range (plus t)
  · obtain ⟨q, rfl⟩ := hb
    rw [Grassmannian.chartMatrix_apply_self, normalized_pivot p t ht]
  · rw [Grassmannian.chartMatrix_apply_of_notMem _ _ _ hb]
    rfl

end FanoThreefolds.PanelB.Plucker
end
