import FanoThreefolds.NativeGenusNineConstructionMixedMinors

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

private theorem mask_diag : ∀ (b : Bool) (i : Fin 3),
    chartIndex (fun j => if b then decide (j ≠ i) else decide (j = i)) = mixedIndex b i i := by decide

private theorem slots_cover : ∀ i : Fin 14, i = 0 ∨ i = 13 ∨
    ∃ (b : Bool) (r s : Fin 3), i = mixedIndex b r s := by decide

/-- Over a residue field, a symmetric three-by-three matrix with zero
diagonal and zero adjugate has every entry zero. -/
theorem zero_of_diagonal_adjugate {K : Type u} [Field K] (B : Frame.Block K)
    (sym : B.IsSymm) (hd : ∀ i, B i i = 0) (adj : B.adjugate = 0) : B = 0 := by
  obtain ⟨h00, h11, h22⟩ := Frame.adjugate_diagonals B sym
  have h12 : B 1 2 = 0 := by simpa [adj, hd] using h00.symm
  have h02 : B 0 2 = 0 := by simpa [adj, hd] using h11.symm
  have h01 : B 0 1 = 0 := by simpa [adj, hd] using h22.symm
  have h10 : B 1 0 = 0 := (congrFun (congrFun sym 0) 1).trans h01
  have h20 : B 2 0 = 0 := (congrFun (congrFun sym 0) 2).trans h02
  have h21 : B 2 1 = 0 := (congrFun (congrFun sym 1) 2).trans h12
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | exact hd _
    | exact h01
    | exact h10
    | exact h02
    | exact h20
    | exact h12
    | exact h21

theorem all_zero_of_transversals {K : Type u} [Field K] (M : Matrix (Fin 3) (Fin 6) K)
    (q : Fin 14 → K) (h : Primitive.expand q = increasingMinors M)
    (zero : ∀ m : Fin 3 → Bool, q (chartIndex m) = 0) : ∀ i, q i = 0 := by
  have x : q 0 = 0 := zero (fun _ => false)
  have y : q 13 = 0 := zero (fun _ => true)
  have mixedZero (b : Bool) : Frame.mixed (halfBlock b M) (halfBlock (!b) M) = 0 := by
    apply zero_of_diagonal_adjugate _ (primitive_mixed_symm b M q h)
    · intro i
      rw [mixed_of_primitive b M q h, ← mask_diag]
      exact zero _
    · rw [Frame.adjugate_mixed]
      have det : (halfBlock b M).det = 0 := by
        cases b
        · exact (diagonal_minors M q h).1.trans x
        · exact (diagonal_minors M q h).2.trans y
      rw [det, zero_smul]
  intro i
  rcases slots_cover i with rfl | rfl | ⟨b, i, j, rfl⟩
  · exact x
  · exact y
  · rw [← mixed_of_primitive b M q h, mixedZero]
    rfl

/-- The eight transversal minors generate the unit ideal in the coordinate
ring of every normalized primitive frame. The residue-field argument also
applies when the original coefficient ring has nilpotents. -/
theorem transversal_span {R : Type u} [CommRing R] (M : Matrix (Fin 3) (Fin 6) R)
    (q : Fin 14 → R) (h : Primitive.expand q = increasingMinors M) (t : Fin 14) (ht : q t = 1) :
    Ideal.span (Set.range (fun m : Fin 3 → Bool => q (chartIndex m))) = ⊤ := by
  classical
  by_contra htop
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ htop
  letI : P.IsMaximal := hP
  letI := Ideal.Quotient.field P
  let φ := Ideal.Quotient.mk P
  have hz (m : Fin 3 → Bool) : (φ ∘ q) (chartIndex m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨m, rfl⟩))
  have impossible := all_zero_of_transversals (M.map φ) (φ ∘ q) (expand_map φ q M h) hz t
  simpa [Function.comp_apply, ht] using impossible

end FanoThreefolds.PanelE.GenusNine.Transversal
