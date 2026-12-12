import FanoThreefolds.NativeGenusNineConstructionCoordinates

open AlgebraicGeometry
universe u

namespace FanoThreefolds.PanelE.GenusNine

section
variable {R : Type u} [CommRing R]

/-- The standard symplectic pairing of two rows in the chosen split basis. -/
def symplecticRowPair (M : Matrix (Fin 3) (Fin 6) R) (a b : Fin 3) : R :=
    M a 0 * M b 3 - M a 3 * M b 0
  + (M a 1 * M b 4 - M a 4 * M b 1)
  + (M a 2 * M b 5 - M a 5 * M b 2)

/-- Ordered minors permit repeated indices, in which case the determinant vanishes. -/
def minorAt (M : Matrix (Fin 3) (Fin 6) R) (a b c : Fin 6) : R :=
  (M.submatrix id (![a, b, c] : Fin 3 → Fin 6)).det

theorem minorAt_column (M : Matrix (Fin 3) (Fin 6) R) (c : Column) :
    minorAt M (c 0) (c 1) (c 2) = Grassmannian.plucker M c := by
  have cols : (![c 0, c 1, c 2] : Fin 3 → Fin 6) = c := by
    funext i
    fin_cases i <;> rfl
  unfold minorAt Grassmannian.plucker
  rw [cols]

def contractedMinor (M : Matrix (Fin 3) (Fin 6) R) (j : Fin 6) : R :=
  minorAt M 0 3 j + minorAt M 1 4 j + minorAt M 2 5 j

theorem contractedMinor_eq (M : Matrix (Fin 3) (Fin 6) R) (j : Fin 6) :
    contractedMinor M j =
      symplecticRowPair M 0 1 * M 2 j - symplecticRowPair M 0 2 * M 1 j +
        symplecticRowPair M 1 2 * M 0 j := by
  simp [contractedMinor, minorAt, symplecticRowPair, Matrix.det_fin_three, Matrix.submatrix_apply]
  <;> ring

/-- Equality of the chart ideals, including over rings with nilpotents. -/
theorem contractedMinor_span_eq (M : Matrix (Fin 3) (Fin 6) R) (c : Column)
    (pivot : ∀ a b : Fin 3, M a (c b) = if a = b then 1 else 0) :
    Ideal.span (Set.range (contractedMinor M)) =
      Ideal.span ({symplecticRowPair M 0 1, symplecticRowPair M 0 2, symplecticRowPair M 1 2} : Set R) := by
  let I : Ideal R :=
    Ideal.span ({symplecticRowPair M 0 1, symplecticRowPair M 0 2, symplecticRowPair M 1 2} : Set R)
  have first : symplecticRowPair M 0 1 ∈ I := Ideal.subset_span (by simp)
  have second : symplecticRowPair M 0 2 ∈ I := Ideal.subset_span (by simp)
  have third : symplecticRowPair M 1 2 ∈ I := Ideal.subset_span (by simp)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z ⟨j, rfl⟩
    rw [contractedMinor_eq]
    exact I.add_mem (I.sub_mem (I.mul_mem_right _ first) (I.mul_mem_right _ second))
      (I.mul_mem_right _ third)
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have value (j : Fin 3) : contractedMinor M (c j) ∈ Ideal.span (Set.range (contractedMinor M)) :=
      Ideal.subset_span ⟨c j, rfl⟩
    rcases hz with rfl | rfl | rfl
    · simpa [contractedMinor_eq, pivot] using value 2
    · have negmem : -symplecticRowPair M 0 2 ∈ Ideal.span (Set.range (contractedMinor M)) := by
        simpa [contractedMinor_eq, pivot] using value 1
      simpa using (Ideal.span (Set.range (contractedMinor M))).neg_mem negmem
    · simpa [contractedMinor_eq, pivot] using value 0

/-- Apply the ideal identity on the actual normalized quotient chart of Gr(3,6). -/
theorem chart_contractedMinor_span_eq (c : Column)
    (v : Grassmannian.ChartIndex.{u} (k := 3) (n := 6) c → R) :
    let M := Grassmannian.chartMatrix (k := 3) (n := 6) c v
    Ideal.span (Set.range (contractedMinor M)) =
      Ideal.span ({symplecticRowPair M 0 1, symplecticRowPair M 0 2, symplecticRowPair M 1 2} : Set R) :=
  contractedMinor_span_eq _ c (Grassmannian.chartMatrix_apply_self (k := 3) (n := 6) c v)

end
end FanoThreefolds.PanelE.GenusNine
