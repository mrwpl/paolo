import FanoThreefolds.NativeGenusNineConstructionContraction

universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

def e (j : Fin 3) : Fin 6 := ⟨j.val, by omega⟩
def f (j : Fin 3) : Fin 6 := ⟨3 + j.val, by omega⟩
def pair (z : Fin 6) : Fin 3 := ⟨z.val % 3, Nat.mod_lt _ (by decide)⟩

@[simp] theorem pair_e (j : Fin 3) : pair (e j) = j := by fin_cases j <;> rfl
@[simp] theorem pair_f (j : Fin 3) : pair (f j) = j := by fin_cases j <;> rfl

def chosen (m : Fin 3 → Bool) (j : Fin 3) : Fin 6 := if m j then f j else e j
def other (m : Fin 3 → Bool) (j : Fin 3) : Fin 6 := if m j then e j else f j

@[simp] theorem pair_chosen (m : Fin 3 → Bool) (j : Fin 3) : pair (chosen m j) = j := by
  cases h : m j <;> simp [chosen, h]

@[simp] theorem pair_other (m : Fin 3 → Bool) (j : Fin 3) : pair (other m j) = j := by
  cases h : m j <;> simp [other, h]

theorem e_ne_f (j : Fin 3) : e j ≠ f j := by fin_cases j <;> decide

theorem other_ne_chosen (m : Fin 3 → Bool) (j : Fin 3) : other m j ≠ chosen m j := by
  cases h : m j <;> simp [other, chosen, h, e_ne_f, Ne.symm (e_ne_f j)]

theorem partition (m : Fin 3 → Bool) (z : Fin 6) :
    z = chosen m (pair z) ∨ z = other m (pair z) := by
  have h : z = e (pair z) ∨ z = f (pair z) := by fin_cases z <;> decide
  cases b : m (pair z)
  · simpa only [chosen, other, b, Bool.false_eq_true, if_false] using h
  · simpa only [chosen, other, b, if_true] using h.symm

def pivot (m : Fin 3 → Bool) : Column where
  toFun := chosen m
  inj' := fun i j h => by simpa only [pair_chosen] using congrArg pair h

def chartIndex (m : Fin 3 → Bool) : Fin 14 :=
  (orderedSlot (chosen m 0) (chosen m 1) (chosen m 2)).2

theorem positive_pivot (m : Fin 3 → Bool) :
    orderedSlot (pivot m 0) (pivot m 1) (pivot m 2) = (false, chartIndex m) := by
  change orderedSlot (chosen m 0) (chosen m 1) (chosen m 2) = (false, chartIndex m)
  cases h0 : m 0 <;> cases h1 : m 1 <;> cases h2 : m 2 <;>
    simp [chartIndex, chosen, h0, h1, h2] <;> rfl

/-- Coordinates of the complementary signed block after exchanging the
symplectic pairs in the selected subset. -/
def entries {R : Type*} [CommRing R] (m : Fin 3 → Bool)
    (M : Matrix (Fin 3) (Fin 6) R) (i j : Fin 3) : R :=
  if m j then -M i (e j) else M i (f j)

variable {R : Type u} [CommRing R]

theorem pairing (m : Fin 3 → Bool) (M : Matrix (Fin 3) (Fin 6) R)
    (hp : ∀ i j : Fin 3, M i (chosen m j) = if i = j then 1 else 0) (a b : Fin 3) :
    symplecticRowPair M a b = entries m M b a - entries m M a b := by
  have term (j : Fin 3) :
      M a (e j) * M b (f j) - M a (f j) * M b (e j) =
        (if a = j then 1 else 0) * entries m M b j -
          entries m M a j * (if b = j then 1 else 0) := by
    rw [← hp a j, ← hp b j]
    cases h : m j <;> simp [chosen, entries, h] <;> ring
  change (M a (e 0) * M b (f 0) - M a (f 0) * M b (e 0)) +
    (M a (e 1) * M b (f 1) - M a (f 1) * M b (e 1)) +
    (M a (e 2) * M b (f 2) - M a (f 2) * M b (e 2)) = _
  rw [term 0, term 1, term 2]
  fin_cases a <;> fin_cases b <;> simp <;> ring

def slot (i j : Fin 3) : Fin 6 := (![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]] : Matrix (Fin 3) (Fin 3) (Fin 6)) i j

def block (q : Fin 6 → R) (i j : Fin 3) : R := q (slot i j)

theorem block_symm (q : Fin 6 → R) (i j : Fin 3) : block q i j = block q j i := by
  fin_cases i <;> fin_cases j <;> rfl

def upper (B : Matrix (Fin 3) (Fin 3) R) : Fin 6 → R := ![B 0 0, B 0 1, B 0 2, B 1 1, B 1 2, B 2 2]

@[simp] theorem upper_block (q : Fin 6 → R) : upper (block q) = q := by
  funext j
  fin_cases j <;> rfl

theorem block_upper {B : Matrix (Fin 3) (Fin 3) R}
    (b10 : B 1 0 = B 0 1) (b20 : B 2 0 = B 0 2) (b21 : B 2 1 = B 1 2) :
    block (upper B) = B := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact b10.symm | exact b20.symm | exact b21.symm

/-- Normalized matrix of the graph of a symmetric map on a transversal chart. -/
def graph (m : Fin 3 → Bool) (q : Fin 6 → R) : Matrix (Fin 3) (Fin 6) R :=
  fun i j =>
    let v := pair j
    if j = chosen m v then (if i = v then 1 else 0)
    else if m v then -block q i v else block q i v

@[simp] theorem graph_chosen (m : Fin 3 → Bool) (q : Fin 6 → R) (i j : Fin 3) :
    graph m q i (chosen m j) = if i = j then 1 else 0 := by simp [graph]

theorem graph_other (m : Fin 3 → Bool) (q : Fin 6 → R) (i j : Fin 3) :
    graph m q i (other m j) = if m j then -block q i j else block q i j := by
  simp [graph, other_ne_chosen]

theorem entries_graph (m : Fin 3 → Bool) (q : Fin 6 → R) : entries m (graph m q) = block q := by
  funext i j
  have h := graph_other m q i j
  cases b : m j
  · simpa [entries, other, b] using h
  · simp only [entries, b, if_true]
    simpa [other, b] using congrArg Neg.neg h

theorem graph_isotropic (m : Fin 3 → Bool) (q : Fin 6 → R) (a b : Fin 3) :
    symplecticRowPair (graph m q) a b = 0 := by
  rw [pairing m _ (graph_chosen m q), entries_graph, block_symm q b a, sub_self]

theorem recover (m : Fin 3 → Bool) (M : Matrix (Fin 3) (Fin 6) R)
    (hp : ∀ i j : Fin 3, M i (chosen m j) = if i = j then 1 else 0)
    (h01 : symplecticRowPair M 0 1 = 0) (h02 : symplecticRowPair M 0 2 = 0)
    (h12 : symplecticRowPair M 1 2 = 0) : graph m (upper (entries m M)) = M := by
  have B := block_upper (B := entries m M)
    (sub_eq_zero.mp ((pairing m M hp 0 1).symm.trans h01))
    (sub_eq_zero.mp ((pairing m M hp 0 2).symm.trans h02))
    (sub_eq_zero.mp ((pairing m M hp 1 2).symm.trans h12))
  funext i z
  rcases partition m z with p | p
  · exact (congrArg (graph m (upper (entries m M)) i) p).trans
      ((graph_chosen _ _ _ _).trans ((hp i (pair z)).symm.trans (congrArg (M i) p.symm)))
  · let j := pair z
    change z = other m j at p
    rw [p, graph_other]
    change (if m j then -(block (upper (entries m M)) i j) else block (upper (entries m M)) i j) = _
    rw [B]
    cases h : m j <;> simp [entries, other, h]

end FanoThreefolds.PanelE.GenusNine.Transversal
