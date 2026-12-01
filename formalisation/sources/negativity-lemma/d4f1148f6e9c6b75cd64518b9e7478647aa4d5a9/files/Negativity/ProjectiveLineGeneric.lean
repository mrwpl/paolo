import Negativity.ProjectiveLineIntegralChart

/-! The zero homogeneous prime as generic point of the standard projective line. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

def projectiveLineGenericPoint (k : Type u) [Field k] : projectiveLine k := by
  change ProjectiveSpectrum (standardGrading k)
  refine ⟨⊥, ?_, ?_⟩
  · change (⊥ : Ideal (MvPolynomial (Fin 2) k)).IsPrime
    infer_instance
  · intro h
    have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈
        standardGrading k 1 := by
      rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
    have hmem := HomogeneousIdeal.mem_irrelevant_of_mem (standardGrading k)
      (by decide : 0 < 1) hX
    have hb := h hmem
    change (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈
      (⊥ : Ideal (MvPolynomial (Fin 2) k)) at hb
    simp at hb

theorem projectiveLineGenericPoint_mem_basicOpen
    (k : Type u) [Field k] (f : MvPolynomial (Fin 2) k) (hf : f ≠ 0) :
    projectiveLineGenericPoint k ∈ Proj.basicOpen (standardGrading k) f := by
  rw [Proj.mem_basicOpen]
  change f ∉ (⊥ : Ideal (MvPolynomial (Fin 2) k))
  simpa using hf

theorem projectiveLineGenericPoint_mem_nonempty_open
    (k : Type u) [Field k] (U : (projectiveLine k).Opens)
    (hU : (U : Set (projectiveLine k)).Nonempty) :
    projectiveLineGenericPoint k ∈ U := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨W, ⟨V, hV, hVW⟩, hxW, hWU⟩ :=
    (Proj.isBasis_basicOpen (standardGrading k)).exists_subset_of_mem_open
      hx U.isOpen
  obtain ⟨f, rfl⟩ := hV
  subst W
  have hf : f ≠ 0 := by
    intro hf
    subst f
    simp at hxW
  exact hWU (projectiveLineGenericPoint_mem_basicOpen k f hf)

/-- The zero homogeneous prime belongs to every nonempty open, so the
standard projective line is irreducible. -/
theorem projectiveLine_irreducibleSpace (k : Type u) [Field k] :
    IrreducibleSpace (projectiveLine k) := by
  have hpre : PreirreducibleSpace (projectiveLine k) :=
    (preirreducibleSpace_iff_open_dense (projectiveLine k)).mpr (by
      intro s hs hne
      apply dense_iff_inter_open.mpr
      intro t ht htne
      exact ⟨projectiveLineGenericPoint k,
        projectiveLineGenericPoint_mem_nonempty_open k ⟨t, ht⟩ htne,
        projectiveLineGenericPoint_mem_nonempty_open k ⟨s, hs⟩ hne⟩)
  exact { toPreirreducibleSpace := hpre
          toNonempty := ⟨projectiveLineGenericPoint k⟩ }

/-- The standard projective line is an integral scheme. -/
theorem projectiveLine_isIntegral (k : Type u) [Field k] :
    IsIntegral (projectiveLine k) := by
  letI : IsReduced (projectiveLine k) := projectiveLine_isReduced
  letI : IrreducibleSpace (projectiveLine k) := projectiveLine_irreducibleSpace k
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Negativity
