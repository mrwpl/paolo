import FanoThreefolds.NativeGenusNineConstructionPrimitive
import FanoThreefolds.NativeGenusNineConstructionContraction

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE.GenusNine

variable {R : Type u} [CommRing R]

def increasingMinors (M : Matrix (Fin 3) (Fin 6) R) (i : Fin 20) : R :=
  let c := Primitive.increasing i
  minorAt M (c 0) (c 1) (c 2)

theorem increasingMinors_eq_plucker (M : Matrix (Fin 3) (Fin 6) R) (i : Fin 20) :
    increasingMinors M i = Grassmannian.plucker M (Primitive.increasing i) :=
  minorAt_column M _

theorem primitive_contraction_of_minors (M : Matrix (Fin 3) (Fin 6) R) :
    Primitive.contraction (increasingMinors M) = contractedMinor M := by
  funext j
  fin_cases j
  · change minorAt M 0 1 4 + minorAt M 0 2 5 = minorAt M 0 3 0 + minorAt M 1 4 0 + minorAt M 2 5 0
    simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring
  · change -(minorAt M 0 1 3) + minorAt M 1 2 5 = minorAt M 0 3 1 + minorAt M 1 4 1 + minorAt M 2 5 1
    simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring
  · change -(minorAt M 0 2 3) + -(minorAt M 1 2 4) = minorAt M 0 3 2 + minorAt M 1 4 2 + minorAt M 2 5 2
    simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring
  · change -(minorAt M 1 3 4) + -(minorAt M 2 3 5) = minorAt M 0 3 3 + minorAt M 1 4 3 + minorAt M 2 5 3
    simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring
  · change minorAt M 0 3 4 + -(minorAt M 2 4 5) = minorAt M 0 3 4 + minorAt M 1 4 4 + minorAt M 2 5 4
    simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring
  · change minorAt M 0 3 5 + minorAt M 1 4 5 = minorAt M 0 3 5 + minorAt M 1 4 5 + minorAt M 2 5 5
    simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring

theorem normalized_primitive_chart_ideal (M : Matrix (Fin 3) (Fin 6) R) (c : Column)
    (pivot : ∀ a b : Fin 3, M a (c b) = if a = b then 1 else 0) :
    Ideal.span (Set.range (Primitive.contraction (increasingMinors M))) =
      Ideal.span ({symplecticRowPair M 0 1, symplecticRowPair M 0 2, symplecticRowPair M 1 2} : Set R) := by
  rw [primitive_contraction_of_minors]
  exact contractedMinor_span_eq M c pivot

/-- Primitive Plücker coordinates on a normalized frame are equivalent to vanishing
of the symplectic form on its row space, over every coefficient ring. -/
theorem normalized_primitive_iff_isotropic (M : Matrix (Fin 3) (Fin 6) R) (c : Column)
    (pivot : ∀ a b : Fin 3, M a (c b) = if a = b then 1 else 0) :
    (∃ q : Fin 14 → R, Primitive.expand q = increasingMinors M) ↔
      symplecticRowPair M 0 1 = 0 ∧ symplecticRowPair M 0 2 = 0 ∧ symplecticRowPair M 1 2 = 0 := by
  rw [Primitive.exists_primitive_coordinates_iff, primitive_contraction_of_minors]
  constructor
  · intro h
    exact ⟨by simpa [contractedMinor_eq, pivot] using h (c 2),
      by simpa [contractedMinor_eq, pivot] using h (c 1),
      by simpa [contractedMinor_eq, pivot] using h (c 0)⟩
  · rintro ⟨h01, h02, h12⟩ j
    simp [contractedMinor_eq, h01, h02, h12]

end FanoThreefolds.PanelE.GenusNine
