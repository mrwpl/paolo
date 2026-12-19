import FanoThreefolds.APIGenusEightConstructionUnit47

open Matrix

universe u 
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian

open API20261208.GenusEight

def pack {V : Type*} (x : V) (r s : Fin 4 → V) (y : Fin 6 → V) : Fin 15 → V :=
  ![x, r 0, r 1, r 2, r 3, s 0, s 1, s 2, s 3, y 0, y 1, y 2, y 3, y 4, y 5]

def first {V : Type*} [Zero V] (v : Fin 3 → V) : Fin 4 → V :=
  ![v 0,v 1,v 2,0]

def second {V : Type*} [Zero V] (v : Fin 3 → V) : Fin 4 → V :=
  ![0,v 0,v 1,v 2]

theorem pack_map {V W : Type*} (x : V) (r s : Fin 4 → V) (y : Fin 6 → V) (f : V → W) :
    (fun i => f (pack x r s y i)) = pack (f x) (fun a => f (r a))
      (fun a => f (s a)) (fun a => f (y a)) := by
  funext i; fin_cases i <;> rfl

section
variable {k : Type u} [Field k]

def pairPart (c : Fin 15 → k) (x : k) (r s : Fin 4 → k) (y : Fin 6 → k) : k :=
  c 0*(x*y 0 - r 0*s 1 + r 1*s 0) + c 1*(x*y 1 - r 0*s 2 + r 2*s 0) +
  c 2*(x*y 2 - r 0*s 3 + r 3*s 0) + c 3*(x*y 3 - r 1*s 2 + r 2*s 1) +
  c 4*(x*y 4 - r 1*s 3 + r 3*s 1) + c 5*(x*y 5 - r 2*s 3 + r 3*s 2)

def rowPart (c : Fin 15 → k) (r s : Fin 4 → k) (y : Fin 6 → k) : k :=
  c 6*(r 0*y 3 - r 1*y 1 + r 2*y 0) + c 7*(r 0*y 4 - r 1*y 2 + r 3*y 0) +
  c 8*(r 0*y 5 - r 2*y 2 + r 3*y 1) + c 9*(r 1*y 5 - r 2*y 4 + r 3*y 3) +
  c 10*(s 0*y 3 - s 1*y 1 + s 2*y 0) + c 11*(s 0*y 4 - s 1*y 2 + s 3*y 0) +
  c 12*(s 0*y 5 - s 2*y 2 + s 3*y 1) + c 13*(s 1*y 5 - s 2*y 4 + s 3*y 3)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1100000 in
theorem evaluate_all (c : Fin 15 → k) (x : k) (r s : Fin 4 → k) (y : Fin 6 → k) :
    ∑ i, c i * TestSlice.quadValues (pack x r s y) i =
      pairPart c x r s y + rowPart c r s y + c 14 * (y 0*y 5 - y 1*y 4 + y 2*y 3) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold pairPart rowPart
  simp only [add_assoc] <;> rfl

private theorem extract_pair (c : Fin 15 → k)
    (eq : ∀ y : Fin 6 → k, ∃ r s : Fin 4 → k, pairPart c 1 r s y = pairPart c 0 r s y) :
    c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 := by
  have vanish (y : Fin 6 → k) :
      c 0*y 0 + c 1*y 1 + c 2*y 2 + c 3*y 3 + c 4*y 4 + c 5*y 5 = 0 := by
    obtain ⟨r,s,h⟩ := eq y
    unfold pairPart at h
    linear_combination h
  constructor
  · simpa using vanish ![1,0,0,0,0,0]
  constructor
  · simpa using vanish ![0,1,0,0,0,0]
  constructor
  · simpa using vanish ![0,0,1,0,0,0]
  constructor
  · simpa using vanish ![0,0,0,1,0,0]
  constructor
  · simpa using vanish ![0,0,0,0,1,0]
  simpa using vanish ![0,0,0,0,0,1]

set_option maxHeartbeats 760000 in
private theorem extract_rows (c : Fin 15 → k)
    (eq : ∀ (y : Fin 6 → k) (t : Fin 3 → k), rowPart c (first t) (second t) y = 0) :
    c 6 = 0 ∧ c 7 = 0 ∧ c 8 = 0 ∧ c 9 = 0 ∧ c 10 = 0 ∧ c 11 = 0 ∧ c 12 = 0 ∧ c 13 = 0 := by
  have hc6 : c 6 = 0 := by
    simpa [first,second,rowPart] using eq ![0,0,0,1,0,0] ![1,0,0]
  refine ⟨hc6, ?_⟩
  constructor
  · simpa [first,second,rowPart] using eq ![0,0,0,0,1,0] ![1,0,0]
  constructor
  · simpa [first,second,rowPart] using eq ![0,0,1,0,0,0] ![0,0,1]
  constructor
  · simpa [first,second,rowPart] using eq ![0,0,0,0,0,1] ![0,1,0]
  constructor
  · simpa [first,second,rowPart] using eq ![0,1,0,0,0,0] ![1,0,0]
  constructor
  · simpa [first,second,rowPart,hc6] using eq ![1,0,0,0,0,0] ![0,0,1]
  constructor
  · simpa [first,second,rowPart] using eq ![0,1,0,0,0,0] ![0,0,1]
  simpa [first,second,rowPart] using eq ![0,0,0,1,0,0] ![0,0,1]

set_option maxHeartbeats 850000 in
/-- On each fixed six-tuple of the last coordinates it suffices to have
all translates of the two indicated rows. No condition is imposed on
the two translating terms. -/
theorem independent_values (c : Fin 15 → k)
    (eq : ∀ y : Fin 6 → k, ∃ r s : Fin 4 → k, ∀ x : k, ∀ t : Fin 3 → k,
      ∑ i, c i * TestSlice.quadValues (pack x (first t + r) (second t + s) y) i = 0) :
    ∀ i, c i = 0 := by
  simp only [evaluate_all] at eq
  obtain ⟨a,b,d,e,f,g⟩ := extract_pair c (by
    intro y
    obtain ⟨r,s,h⟩ := eq y
    exact ⟨first (0 : Fin 3 → k) + r,second (0 : Fin 3 → k) + s,
      add_right_cancel (add_right_cancel ((h 1 0).trans (h 0 0).symm))⟩)
  simp only [pairPart,a,b,d,e,f,g,zero_mul,zero_add] at eq
  obtain ⟨i,j,l,m,n,p,q,u⟩ := extract_rows c (by
    intro y t
    obtain ⟨r,s,h⟩ := eq y
    have rel := add_right_cancel ((h 0 t).trans (h 0 0).symm)
    simp only [rowPart,Pi.add_apply,first,second,Pi.zero_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at rel ⊢
    linear_combination rel)
  obtain ⟨r,s,h⟩ := eq ![1,0,0,0,0,1]
  have last : c 14 = 0 := by simpa [rowPart,i,j,l,m,n,p,q,u] using h 0 0
  intro w
  fin_cases w <;> assumption

end
end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
