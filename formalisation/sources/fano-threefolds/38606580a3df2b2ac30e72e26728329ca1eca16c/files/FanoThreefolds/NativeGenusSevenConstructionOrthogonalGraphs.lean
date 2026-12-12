import FanoThreefolds.NativeGenusSevenConstructionSpinFrames
import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.ChartMatrix

open AlgebraicGeometry CategoryTheory Matrix
open scoped Matrix
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
variable {R : Type*} [CommRing R]

/-- Hyperbolic pairs in the ten-dimensional split quadratic module. -/
def e (i : Fin 5) : Fin 10 := Fin.castAdd 5 i
def f (i : Fin 5) : Fin 10 := Fin.natAdd 5 i
def pair (j : Fin 10) : Fin 5 := ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩

@[simp] theorem pair_e (i : Fin 5) : pair (e i) = i := by fin_cases i <;> rfl
@[simp] theorem pair_f (i : Fin 5) : pair (f i) = i := by fin_cases i <;> rfl

def chosen (m : Fin 5 → Bool) (j : Fin 5) : Fin 10 := if m j then f j else e j
def other (m : Fin 5 → Bool) (j : Fin 5) : Fin 10 := if m j then e j else f j

@[simp] theorem pair_chosen (m : Fin 5 → Bool) (j : Fin 5) : pair (chosen m j) = j := by
  cases h : m j <;> simp [chosen, h]
@[simp] theorem pair_other (m : Fin 5 → Bool) (j : Fin 5) : pair (other m j) = j := by
  cases h : m j <;> simp [other, h]

theorem e_ne_f (j : Fin 5) : e j ≠ f j := by fin_cases j <;> decide

theorem other_ne_chosen (m : Fin 5 → Bool) (j : Fin 5) : other m j ≠ chosen m j := by
  cases h : m j <;> simp [other, chosen, h, e_ne_f, Ne.symm (e_ne_f j)]

theorem partition (m : Fin 5 → Bool) (j : Fin 10) :
    j = chosen m (pair j) ∨ j = other m (pair j) := by
  have h : j = e (pair j) ∨ j = f (pair j) := by fin_cases j <;> decide
  cases b : m (pair j)
  · simpa only [chosen, other, b, Bool.false_eq_true, if_false] using h
  · simpa only [chosen, other, b, if_true] using h.symm

def pivot (m : Fin 5 → Bool) : Fin 5 ↪ Fin 10 where
  toFun := chosen m
  inj' := fun _ _ h => by simpa only [pair_chosen] using congrArg pair h

def splitNorm (v : Fin 10 → R) : R := ∑ j, v (e j) * v (f j)
def splitPolar (v w : Fin 10 → R) : R := ∑ j, (v (e j)*w (f j) + v (f j)*w (e j))

theorem norm_add (v w : Fin 10 → R) :
    splitNorm (v+w) = splitNorm v + splitNorm w + splitPolar v w := by
  simp only [splitNorm, splitPolar, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem norm_in_frame (m : Fin 5 → Bool) (v : Fin 10 → R) :
    splitNorm v = ∑ j, v (chosen m j) * v (other m j) := by
  apply Finset.sum_congr rfl
  intro j _
  cases h : m j <;> simp [chosen, other, h, mul_comm]

theorem polar_in_frame (m : Fin 5 → Bool) (v w : Fin 10 → R) :
    splitPolar v w = ∑ j, (v (chosen m j)*w (other m j) + v (other m j)*w (chosen m j)) := by
  apply Finset.sum_congr rfl
  intro j _
  cases h : m j <;> simp [chosen, other, h, add_comm]

def graph (m : Fin 5 → Bool) (a : Fin 10 → R) : Matrix (Fin 5) (Fin 10) R :=
  fun i j => if j = chosen m (pair j) then (if i = pair j then 1 else 0)
    else PanelB.Plucker.entries a i (pair j)

@[simp] theorem graph_chosen (m : Fin 5 → Bool) (a : Fin 10 → R) (i j : Fin 5) :
    graph m a i (chosen m j) = if i = j then 1 else 0 := by simp [graph]

@[simp] theorem graph_other (m : Fin 5 → Bool) (a : Fin 10 → R) (i j : Fin 5) :
    graph m a i (other m j) = PanelB.Plucker.entries a i j := by simp [graph, other_ne_chosen]

def TotallyIsotropic (M : Matrix (Fin 5) (Fin 10) R) : Prop :=
  ∀ w : Fin 5 → R, splitNorm (w ᵥ* M) = 0

/-- All linear combinations of all five rows are isotropic for the actual split
quadratic form, including over nonreduced coefficient rings and in characteristic two. -/
theorem graph_isotropic (m : Fin 5 → Bool) (a : Fin 10 → R) : TotallyIsotropic (graph m a) := by
  intro w
  rw [norm_in_frame m]
  have left (j : Fin 5) : (w ᵥ* graph m a) (chosen m j) = w j := by
    simp [Matrix.vecMul, dotProduct, graph_chosen]
  have right (j : Fin 5) :
      (w ᵥ* graph m a) (other m j) = ∑ i, w i * PanelB.Plucker.entries a i j := by
    simp [Matrix.vecMul, dotProduct, graph_other]
  simp only [left, right]
  simp [Fin.sum_univ_succ, PanelB.Plucker.entries] <;> ring

def upper (B : Matrix (Fin 5) (Fin 5) R) : Fin 10 → R :=
  ![B 0 1, B 0 2, B 0 3, B 0 4, B 1 2, B 1 3, B 1 4, B 2 3, B 2 4, B 3 4]

theorem upper_entries (a : Fin 10 → R) : upper (PanelB.Plucker.entries a) = a := by
  funext i
  fin_cases i <;> rfl

theorem entries_upper (B : Matrix (Fin 5) (Fin 5) R) (diag : ∀ i, B i i = 0)
    (skew : ∀ i j, B i j + B j i = 0) : PanelB.Plucker.entries (upper B) = B := by
  have anti (i j : Fin 5) : -(B i j) = B j i := calc
    -(B i j) = (B i j + B j i) - B i j := by rw [skew, zero_sub]
    _ = B j i := by ring
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (diag _).symm | exact anti _ _

theorem recover (m : Fin 5 → Bool) (M : Matrix (Fin 5) (Fin 10) R)
    (hp : ∀ i j : Fin 5, M i (chosen m j) = if i=j then 1 else 0) (hi : TotallyIsotropic M) :
    graph m (upper (fun i j => M i (other m j))) = M := by
  classical
  let B : Matrix (Fin 5) (Fin 5) R := fun i j => M i (other m j)
  let w (i : Fin 5) : Fin 5 → R := Pi.single i 1
  have basis (i : Fin 5) : w i ᵥ* M = M i := by
    funext j
    simp [w, Matrix.vecMul, dotProduct, Pi.single_apply]
  have zero (i : Fin 5) : splitNorm (M i) = 0 := (congrArg splitNorm (basis i)).symm.trans (hi _)
  have diag (i : Fin 5) : B i i = 0 := by
    have h := zero i
    rw [norm_in_frame m] at h
    simpa [hp, B] using h
  have skew (i j : Fin 5) : B i j + B j i = 0 := by
    have h := hi (w i + w j)
    simp only [Matrix.add_vecMul, basis, norm_add, zero, zero_add] at h
    rw [polar_in_frame m, Finset.sum_add_distrib] at h
    simpa [hp, B, add_comm] using h
  have eh := entries_upper B diag skew
  funext i j
  rcases partition m j with h | h
  · exact (congrArg (graph m (upper B) i) h).trans ((graph_chosen _ _ _ _).trans
      ((hp _ _).symm.trans (congrArg (M i) h.symm)))
  · exact (congrArg (graph m (upper B) i) h).trans ((graph_other _ _ _ _).trans
      ((congrFun (congrFun eh i) (pair j)).trans (congrArg (M i) h.symm)))

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
