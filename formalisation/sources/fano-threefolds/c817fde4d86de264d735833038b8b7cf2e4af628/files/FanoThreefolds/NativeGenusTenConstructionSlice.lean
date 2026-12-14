import FanoThreefolds.NativeGenusTenConstructionGraph

namespace FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Five hyperplanes for the degree computation. -/
def conditions (x : Fin 14 → R) : Prop :=
  x 1 = 0 ∧ x 2 = 0 ∧ x 5 = 0 ∧ x 3 + x 0 = 0 ∧ x 4 + x 0 = 0

theorem pivot_ne (x : Fin 14 → R) (h : conditions x)
    (a : Fin 6) (ne : x (Fin.castAdd 8 a) ≠ 0) : x 0 ≠ 0 := by
  rintro zero
  obtain ⟨hj, hq, he, hi, hf⟩ := h
  rw [zero, add_zero] at hi hf
  apply ne
  fin_cases a
  · exact zero
  · exact hj
  · exact hq
  · exact hi
  · exact hf
  · exact he

/-- The three independent univariate equations in the order f, i, t. -/
def roots (y : Fin 3 → R) : Prop :=
  y 0 ^ 3 = 1 ∧ y 1 ^ 3 = 1 ∧ y 2 ^ 2 - y 2 + 1 = 0

private theorem graph_two (a : Fin 5 → R) (he : a 0 = 0) (hj : a 3 = 0) :
    graph a 2 = -(a 4 ^ 2 - a 1 * a 2 * a 4 + (a 1 * a 2) ^ 2) := by
  simp [graph, he, hj] <;> ring

private theorem graph_three (a : Fin 5 → R) (he : a 0 = 0) (hj : a 3 = 0) :
    graph a 3 + graph a 0 = 1 - a 2 ^ 3 := by
  simp [graph, he, hj] <;> ring

private theorem graph_four (a : Fin 5 → R) (he : a 0 = 0) (hj : a 3 = 0) :
    graph a 4 + graph a 0 = 1 - a 1 ^ 3 := by
  simp [graph, he, hj] <;> ring

theorem graph_conditions (a : Fin 5 → R) :
    conditions (graph a) ↔ a 0 = 0 ∧ a 3 = 0 ∧ a 1 ^ 3 = 1 ∧ a 2 ^ 3 = 1 ∧
      a 4 ^ 2 - a 1 * a 2 * a 4 + (a 1 * a 2) ^ 2 = 0 := by
  constructor
  · rintro ⟨j, q, e, i, f⟩
    have he : a 0 = 0 := e
    have hj : a 3 = 0 := j
    rw [graph_two a he hj, neg_eq_zero] at q
    rw [graph_three a he hj, sub_eq_zero] at i
    rw [graph_four a he hj, sub_eq_zero] at f
    exact ⟨he, hj, f.symm, i.symm, q⟩
  · rintro ⟨he, hj, f, i, q⟩
    refine ⟨hj, ?_, he, ?_, ?_⟩
    · rw [graph_two a he hj, q, neg_zero]
    · rw [graph_three a he hj, i, sub_self]
    · rw [graph_four a he hj, f, sub_self]

/-- The inverse of fi is (fi)² on the slice, so both directions are polynomial. -/
def toRoots (a : Fin 5 → R) : Fin 3 → R := ![a 1, a 2, (a 1 * a 2) ^ 2 * a 4]
def toParameters (y : Fin 3 → R) : Fin 5 → R := ![0, y 0, y 1, 0, y 0 * y 1 * y 2]

theorem toRoots_map (φ : R →+* S) (a : Fin 5 → R) :
    φ ∘ toRoots a = toRoots (φ ∘ a) := by
  funext b
  fin_cases b <;> simp [toRoots]

theorem toParameters_map (φ : R →+* S) (y : Fin 3 → R) :
    φ ∘ toParameters y = toParameters (φ ∘ y) := by
  funext b
  fin_cases b <;> simp [toParameters]

theorem roots_of_conditions (a : Fin 5 → R) (h : conditions (graph a)) :
    roots (toRoots a) := by
  obtain ⟨_, _, f, i, q⟩ := (graph_conditions a).mp h
  let z := a 1 * a 2
  have cube : z ^ 3 = 1 := by rw [show z = a 1 * a 2 from rfl, mul_pow, f, i, one_mul]
  refine ⟨f, i, ?_⟩
  change (z ^ 2 * a 4) ^ 2 - z ^ 2 * a 4 + 1 = 0
  change a 4 ^ 2 - z * a 4 + z ^ 2 = 0 at q
  calc
    _ = z * (a 4 ^ 2 - z * a 4 + z ^ 2) + (z ^ 3 - 1) * (z * a 4 ^ 2 - 1) := by ring
    _ = 0 := by rw [q, cube, sub_self, mul_zero, zero_mul, add_zero]

theorem conditions_of_roots (y : Fin 3 → R) (h : roots y) :
    conditions (graph (toParameters y)) := by
  apply (graph_conditions _).mpr
  refine ⟨rfl, rfl, h.1, h.2.1, ?_⟩
  let z := y 0 * y 1
  change (z * y 2) ^ 2 - z * (z * y 2) + z ^ 2 = 0
  calc
    _ = z ^ 2 * (y 2 ^ 2 - y 2 + 1) := by ring
    _ = 0 := by rw [h.2.2, mul_zero]

theorem toParameters_toRoots (a : Fin 5 → R) (h : conditions (graph a)) :
    toParameters (toRoots a) = a := by
  obtain ⟨e, j, f, i, _⟩ := (graph_conditions a).mp h
  funext b
  fin_cases b
  · exact e.symm
  · rfl
  · rfl
  · exact j.symm
  · change a 1 * a 2 * ((a 1 * a 2) ^ 2 * a 4) = a 4
    calc
      _ = (a 1 * a 2) ^ 3 * a 4 := by ring
      _ = a 4 := by rw [mul_pow, f, i, one_mul, one_mul]

theorem toRoots_toParameters (y : Fin 3 → R) (h : roots y) :
    toRoots (toParameters y) = y := by
  funext b
  fin_cases b
  · rfl
  · rfl
  · change (y 0 * y 1) ^ 2 * (y 0 * y 1 * y 2) = y 2
    calc
      _ = (y 0 * y 1) ^ 3 * y 2 := by ring
      _ = y 2 := by rw [mul_pow, h.1, h.2.1, one_mul, one_mul]

/-- Valid over every test ring, without reducedness or a choice of roots. -/
def solutionsEquiv (R : Type*) [CommRing R] :
    {a : Fin 5 → R // conditions (graph a)} ≃ {y : Fin 3 → R // roots y} where
  toFun a := ⟨toRoots a.val, roots_of_conditions _ a.property⟩
  invFun y := ⟨toParameters y.val, conditions_of_roots _ y.property⟩
  left_inv a := Subtype.ext (toParameters_toRoots _ a.property)
  right_inv y := Subtype.ext (toRoots_toParameters _ y.property)

end FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
