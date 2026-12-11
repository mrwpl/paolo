import FanoThreefolds.NativeGenusNineConstructionCoordinates

open AlgebraicGeometry MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusNine.Primitive

def increasing : Fin 20 → Column :=
  ![triple 0 1 2 (by decide) (by decide) (by decide),
    triple 0 1 3 (by decide) (by decide) (by decide),
    triple 0 1 4 (by decide) (by decide) (by decide),
    triple 0 1 5 (by decide) (by decide) (by decide),
    triple 0 2 3 (by decide) (by decide) (by decide),
    triple 0 2 4 (by decide) (by decide) (by decide),
    triple 0 2 5 (by decide) (by decide) (by decide),
    triple 0 3 4 (by decide) (by decide) (by decide),
    triple 0 3 5 (by decide) (by decide) (by decide),
    triple 0 4 5 (by decide) (by decide) (by decide),
    triple 1 2 3 (by decide) (by decide) (by decide),
    triple 1 2 4 (by decide) (by decide) (by decide),
    triple 1 2 5 (by decide) (by decide) (by decide),
    triple 1 3 4 (by decide) (by decide) (by decide),
    triple 1 3 5 (by decide) (by decide) (by decide),
    triple 1 4 5 (by decide) (by decide) (by decide),
    triple 2 3 4 (by decide) (by decide) (by decide),
    triple 2 3 5 (by decide) (by decide) (by decide),
    triple 2 4 5 (by decide) (by decide) (by decide),
    triple 3 4 5 (by decide) (by decide) (by decide)]

variable {R : Type u} [CommRing R]

def expand (q : Fin 14 → R) (j : Fin 20) : R :=
  let c := increasing j
  let s := orderedSlot (c 0) (c 1) (c 2)
  if s.1 then -q s.2 else q s.2

def restrict (p : Fin 20 → R) : Fin 14 → R :=
  ![p 0,
    p 10,
    -(p 4),
    p 1,
    -(p 5),
    p 2,
    p 3,
    p 9,
    -(p 8),
    p 7,
    -(p 14),
    p 13,
    p 16,
    p 19]

/-- The six coordinates of contraction with the standard symplectic form. -/
def contraction (p : Fin 20 → R) : Fin 6 → R :=
  ![p 2 + p 6,
    -(p 1) + p 12,
    -(p 4) + -(p 11),
    -(p 13) + -(p 17),
    p 7 + -(p 18),
    p 8 + p 15]

theorem restrict_expand (q : Fin 14 → R) : restrict (expand q) = q := by
  funext i
  fin_cases i
  · change q 0 = q 0
    ring
  · change q 1 = q 1
    ring
  · change -(-(q 2)) = q 2
    ring
  · change q 3 = q 3
    ring
  · change -(-(q 4)) = q 4
    ring
  · change q 5 = q 5
    ring
  · change q 6 = q 6
    ring
  · change q 7 = q 7
    ring
  · change -(-(q 8)) = q 8
    ring
  · change q 9 = q 9
    ring
  · change -(-(q 10)) = q 10
    ring
  · change q 11 = q 11
    ring
  · change q 12 = q 12
    ring
  · change q 13 = q 13
    ring

theorem contraction_expand (q : Fin 14 → R) (j : Fin 6) :
    contraction (expand q) j = 0 := by
  fin_cases j
  · change q 5 + -(q 5) = 0
    ring
  · change -(q 3) + q 3 = 0
    ring
  · change -(-(q 2)) + -(q 2) = 0
    ring
  · change -(q 11) + -(-(q 11)) = 0
    ring
  · change q 9 + -(q 9) = 0
    ring
  · change -(q 8) + q 8 = 0
    ring

theorem expand_restrict_of_primitive (p : Fin 20 → R)
    (h : ∀ i, contraction p i = 0) : expand (restrict p) = p := by
  funext i
  fin_cases i
  · change p 0 = p 0
    ring
  · change p 1 = p 1
    ring
  · change p 2 = p 2
    ring
  · change p 3 = p 3
    ring
  · change -(-(p 4)) = p 4
    ring
  · change -(-(p 5)) = p 5
    ring
  · change -(p 2) = p 6
    have hd := h 0
    change p 2 + p 6 = 0 at hd
    linear_combination -hd
  · change p 7 = p 7
    ring
  · change -(-(p 8)) = p 8
    ring
  · change p 9 = p 9
    ring
  · change p 10 = p 10
    ring
  · change -(p 4) = p 11
    have hd := h 2
    change -(p 4) + -(p 11) = 0 at hd
    linear_combination hd
  · change p 1 = p 12
    have hd := h 1
    change -(p 1) + p 12 = 0 at hd
    linear_combination -hd
  · change p 13 = p 13
    ring
  · change -(-(p 14)) = p 14
    ring
  · change -(p 8) = p 15
    have hd := h 5
    change p 8 + p 15 = 0 at hd
    linear_combination -hd
  · change p 16 = p 16
    ring
  · change -(p 13) = p 17
    have hd := h 3
    change -(p 13) + -(p 17) = 0 at hd
    linear_combination hd
  · change p 7 = p 18
    have hd := h 4
    change p 7 + -(p 18) = 0 at hd
    linear_combination hd
  · change p 19 = p 19
    ring

theorem exists_primitive_coordinates_iff (p : Fin 20 → R) :
    (∃ q : Fin 14 → R, expand q = p) ↔ ∀ i, contraction p i = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact contraction_expand q
  · intro h
    exact ⟨restrict p, expand_restrict_of_primitive p h⟩

end FanoThreefolds.PanelE.GenusNine.Primitive
