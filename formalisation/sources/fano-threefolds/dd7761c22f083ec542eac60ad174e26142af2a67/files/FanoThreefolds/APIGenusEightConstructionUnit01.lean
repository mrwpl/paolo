import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame

abbrev Pair := {p : Fin 6 × Fin 6 // p.1 < p.2}
abbrev Column := Fin 2 ↪ Fin 6

def pairs : Fin 15 → Pair :=
  ![⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(0,3), by decide⟩, ⟨(0,4), by decide⟩,
    ⟨(0,5), by decide⟩, ⟨(1,2), by decide⟩, ⟨(1,3), by decide⟩, ⟨(1,4), by decide⟩,
    ⟨(1,5), by decide⟩, ⟨(2,3), by decide⟩, ⟨(2,4), by decide⟩, ⟨(2,5), by decide⟩,
    ⟨(3,4), by decide⟩, ⟨(3,5), by decide⟩, ⟨(4,5), by decide⟩]

def ix : Matrix (Fin 6) (Fin 6) (Fin 15) :=
  ![![0,0,1,2,3,4], ![0,0,5,6,7,8], ![1,5,0,9,10,11],
    ![2,6,9,0,12,13], ![3,7,10,12,0,14], ![4,8,11,13,14,0]]

def column (i j : Fin 6) (h : i ≠ j) : Column where
  toFun := ![i,j]
  inj' := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Ne.symm h]

def plus (i : Fin 15) : Column := column (pairs i).1.1 (pairs i).1.2 (pairs i).2.ne
def minus (i : Fin 15) : Column := column (pairs i).1.2 (pairs i).1.1 (pairs i).2.ne'

abbrev OrderedPair := {p : Fin 6 × Fin 6 // p.1 ≠ p.2}

def orderedColumn : OrderedPair ≃ Column where
  toFun p := column p.val.1 p.val.2 p.property
  invFun c := ⟨(c 0, c 1), c.injective.ne (by decide)⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv c := by ext a; fin_cases a <;> rfl

def signedOrder : Sum (Fin 15) (Fin 15) → OrderedPair :=
  Sum.elim (fun i => ⟨(pairs i).val, (pairs i).property.ne⟩)
    (fun i => ⟨((pairs i).val.2, (pairs i).val.1), (pairs i).property.ne'⟩)

def signedOrderEquiv : Sum (Fin 15) (Fin 15) ≃ OrderedPair where
  toFun := signedOrder
  invFun p := if p.val.1 < p.val.2 then Sum.inl (ix p.val.1 p.val.2)
    else Sum.inr (ix p.val.1 p.val.2)
  left_inv z := by cases z with
                   | inl i => fin_cases i <;> rfl
                   | inr i => fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a,b⟩, h⟩
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> first | rfl | exact (h rfl).elim

def signedColumnEquiv := signedOrderEquiv.trans orderedColumn

/-- Sorted quadruples in the exact order of `pluckerQuadrics`. -/
def quad : Fin 15 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  ![(0,1,2,3), (0,1,2,4), (0,1,2,5), (0,1,3,4), (0,1,3,5), (0,1,4,5),
    (0,2,3,4), (0,2,3,5), (0,2,4,5), (0,3,4,5), (1,2,3,4), (1,2,3,5),
    (1,2,4,5), (1,3,4,5), (2,3,4,5)]

variable {R : Type*} [CommRing R]

def entries (p : Fin 15 → R) (a b : Fin 6) : R :=
  if a < b then p (ix a b) else if b < a then -p (ix b a) else 0

theorem entries_skew (p : Fin 15 → R) (a b : Fin 6) : entries p b a = -entries p a b := by
  rcases lt_trichotomy a b with h|rfl|h <;> simp_all [entries, asymm]

@[simp] theorem entries_self (p : Fin 15 → R) (a : Fin 6) : entries p a a = 0 := by simp [entries]

theorem entries_pair (p : Fin 15 → R) (i : Fin 15) : entries p (pairs i).1.1 (pairs i).1.2 = p i := by
  fin_cases i <;> rfl

def pf (p : Fin 15 → R) (a b c d : Fin 6) :=
  entries p a b * entries p c d - entries p a c * entries p b d + entries p a d * entries p b c

def fifteen (p : Fin 15 → R) (i : Fin 15) := pf p (quad i).1 (quad i).2.1 (quad i).2.2.1 (quad i).2.2.2

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
