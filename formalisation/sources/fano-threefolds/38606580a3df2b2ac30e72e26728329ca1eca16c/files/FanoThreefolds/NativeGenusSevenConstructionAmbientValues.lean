import FanoThreefolds.NativeGenusSevenConstructionCartanValues

namespace FanoThreefolds.PanelE.GenusSeven.Spinor

private theorem vector_entries_ne_zero {R : Type*} [CommRing R]
    {s : R} {a : Fin 10 → R} {y : Fin 5 → R}
    (hs : s ≠ 0) (ha : ∀ i, a i ≠ 0) (hy : ∀ i, y i ≠ 0) (i : Fin 16) :
    vector s a y i ≠ 0 := by
  fin_cases i <;> first | exact hs | exact ha _ | exact hy _

private theorem five_all_ones (k : Type*) [Field k] (i : Fin 5) :
    PanelB.Plucker.five (fun _ : Fin 10 => (1 : k)) i = 1 := by
  have pf : (1 : k) * 1 - 1 * 1 + 1 * 1 = 1 := by
    simp only [mul_one, sub_self, zero_add]
  fin_cases i <;> exact pf

/-- Every coordinate of the scalar-chart graph with all ten entries equal to one is nonzero. -/
theorem graph_all_nonzero (k : Type*) [Field k] (i : Fin 16) :
    graphVector (fun _ : Fin 10 => (1 : k)) i ≠ 0 := by
  have ordinary (a : Fin 5) : PanelB.Plucker.five (fun _ : Fin 10 => (1 : k)) a ≠ 0 :=
    fun hz => one_ne_zero ((five_all_ones k a).symm.trans hz)
  have signed (a : Fin 5) : PanelB.Plucker.signedFive (fun _ : Fin 10 => (1 : k)) a ≠ 0 := by
    fin_cases a
    · exact ordinary 4
    · exact neg_ne_zero.mpr (ordinary 3)
    · exact ordinary 2
    · exact neg_ne_zero.mpr (ordinary 1)
    · exact ordinary 0
  exact vector_entries_ne_zero (s := (1 : k)) (a := fun _ : Fin 10 => (1 : k))
    (y := PanelB.Plucker.signedFive (fun _ : Fin 10 => (1 : k))) one_ne_zero
    (fun _ => one_ne_zero) signed i

end FanoThreefolds.PanelE.GenusSeven.Spinor
