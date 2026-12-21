import FanoThreefolds.NativeGenusNineConstructionFrame
import FanoThreefolds.NativeGenusNineConstructionOrderedMinors
import FanoThreefolds.NativeGenusNineConstructionTransversal

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

def mixedColumnFun (back : Bool) (i j l : Fin 3) : Fin 6 :=
  if l = i then (if back then e j else f j) else (if back then f l else e l)

private theorem mixedColumn_inj : ∀ (back : Bool) (i j a b : Fin 3),
    mixedColumnFun back i j a = mixedColumnFun back i j b → a = b := by decide

def mixedColumn (back : Bool) (i j : Fin 3) : Column :=
  ⟨mixedColumnFun back i j, fun a b => mixedColumn_inj back i j a b⟩

def mixedIndex (back : Bool) (i j : Fin 3) : Fin 14 :=
  if back then ⟨7 + (slot i j).val, by omega⟩ else ⟨1 + (slot i j).val, by omega⟩

theorem mixedColumn_lookup : ∀ (b : Bool) (i j : Fin 3),
    orderedSlot (mixedColumn b i j 0) (mixedColumn b i j 1) (mixedColumn b i j 2) =
      (false, mixedIndex b i j) := by decide

variable {R : Type u} [CommRing R]

def halfBlock (back : Bool) (M : Matrix (Fin 3) (Fin 6) R) : Frame.Block R :=
  fun i j => if back then M i (f j) else M i (e j)

theorem mixedColumn_minor (b : Bool) (M : Matrix (Fin 3) (Fin 6) R) (i j : Fin 3) :
    Frame.mixed (halfBlock b M) (halfBlock (!b) M) i j = Grassmannian.plucker M (mixedColumn b i j) := by
  rw [Frame.mixed_eq_replaced_minor]
  apply congrArg Matrix.det
  ext row col
  rw [Matrix.updateCol_apply, Matrix.submatrix_apply]
  change (if col = i then halfBlock (!b) M row j else halfBlock b M row col) =
    M row (mixedColumnFun b i j col)
  cases b <;> by_cases h : col = i <;> simp only [mixedColumnFun, halfBlock, h,
    ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true]

theorem mixed_of_primitive (b : Bool) (M : Matrix (Fin 3) (Fin 6) R) (q : Fin 14 → R)
    (h : Primitive.expand q = increasingMinors M) (i j : Fin 3) :
    Frame.mixed (halfBlock b M) (halfBlock (!b) M) i j = q (mixedIndex b i j) := by
  rw [mixedColumn_minor, ← ordered_minor M q h, mixedColumn_lookup]
  rfl

theorem diagonal_minors (M : Matrix (Fin 3) (Fin 6) R) (q : Fin 14 → R)
    (h : Primitive.expand q = increasingMinors M) :
    (halfBlock false M).det = q 0 ∧ (halfBlock true M).det = q 13 := by
  have left := congrFun h 0
  have right := congrFun h 19
  constructor
  · change q 0 = (M.submatrix id (![0, 1, 2] : Fin 3 → Fin 6)).det at left
    rw [left]
    apply congrArg Matrix.det
    ext i j
    fin_cases j <;> rfl
  · change q 13 = (M.submatrix id (![3, 4, 5] : Fin 3 → Fin 6)).det at right
    rw [right]
    apply congrArg Matrix.det
    ext i j
    fin_cases j <;> rfl

theorem primitive_mixed_symm (b : Bool) (M : Matrix (Fin 3) (Fin 6) R) (q : Fin 14 → R)
    (h : Primitive.expand q = increasingMinors M) :
    (Frame.mixed (halfBlock b M) (halfBlock (!b) M)).IsSymm := by
  ext i j
  change Frame.mixed _ _ j i = Frame.mixed _ _ i j
  rw [mixed_of_primitive b M q h, mixed_of_primitive b M q h]
  exact congrArg q (show mixedIndex b j i = mixedIndex b i j by
    cases b <;> fin_cases i <;> fin_cases j <;> rfl)

theorem expand_map {S : Type u} [CommRing S] (φ : R →+* S) (q : Fin 14 → R)
    (M : Matrix (Fin 3) (Fin 6) R) (h : Primitive.expand q = increasingMinors M) :
    Primitive.expand (φ ∘ q) = increasingMinors (M.map φ) := by
  funext i
  rw [increasingMinors_eq_plucker, Grassmannian.plucker_map, ← increasingMinors_eq_plucker, ← h]
  let c := Primitive.increasing i
  let s := orderedSlot (c 0) (c 1) (c 2)
  change (if s.1 then -φ (q s.2) else φ (q s.2)) = φ (if s.1 then -q s.2 else q s.2)
  cases hs : s.1 <;> simp [hs]

end FanoThreefolds.PanelE.GenusNine.Transversal
