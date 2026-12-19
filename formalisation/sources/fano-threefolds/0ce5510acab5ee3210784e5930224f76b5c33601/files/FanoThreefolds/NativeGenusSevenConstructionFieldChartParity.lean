import FanoThreefolds.NativeGenusSevenConstructionFieldChartPresentation
import FanoThreefolds.NativeGenusSevenConstructionOrthogonalIntersection

open AlgebraicGeometry CategoryTheory Matrix

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
noncomputable section

/-- Intersection parity over the field is equivalent to the existence of an
even pivot minor which is a unit in the actual chart's section ring. -/
theorem fieldChart_even_test (K : Type u) [Field K] [CharZero K] (c : Fin 5 ↪ Fin 10)
    (y : Spec (.of K) ⟶ columnChart c) :
    let A := fieldChartMatrix K c y
    let M := Grassmannian.chartMatrix (k := 5) (n := 10) c (AffineSpace.toSpecMvPolyIntEquiv _ y)
    (TotallyIsotropic A ∧ Even (Module.finrank K ↥(rowIntersectionWithSecondPlane A))) ↔
      TotallyIsotropic M ∧ ∃ j : Fin 16, IsUnit ((M.submatrix id (pivot (evenMask j))).det) := by
  let A := fieldChartMatrix K c y
  let M := Grassmannian.chartMatrix (k := 5) (n := 10) c (AffineSpace.toSpecMvPolyIntEquiv _ y)
  let φ := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have iso : TotallyIsotropic A ↔ TotallyIsotropic M := isotropic_change_ring φ M
  have minor (j : Fin 16) : IsUnit ((A.submatrix id (chosen (evenMask j))).det) ↔
      IsUnit ((M.submatrix id (pivot (evenMask j))).det) :=
    fieldChartMatrix_unit_minor K c y (pivot (evenMask j))
  constructor
  · rintro ⟨hA,hEven⟩
    obtain ⟨j,hj⟩ := (even_pivot_iff_even_intersection A c (fieldChartMatrix_pivot K c y) hA).2 hEven
    exact ⟨iso.1 hA,j,(minor j).1 hj⟩
  · rintro ⟨hM,j,hj⟩
    have hA := iso.2 hM
    exact ⟨hA,(even_pivot_iff_even_intersection A c (fieldChartMatrix_pivot K c y) hA).1
      ⟨j,(minor j).2 hj⟩⟩

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
