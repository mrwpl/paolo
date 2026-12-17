import FanoThreefolds.NativeGenusNineExistenceGeneralSection
import Mathlib.Algebra.MvPolynomial.Funext

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

private theorem specialize_coefficients {k : Type u} [Field k] (a : Index → k) :
    specialize k (formsOfCoefficients a) = eval a := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [specialize]
  · rintro ⟨i,j⟩
    simp [specialize, coefficient_formsOfCoefficients]

private theorem coefficient_in_image {k : Type u} [Field k] (L : Fin 3 → Form k)
    (ne : Nonempty (sectionIdeal k L).subscheme) :
    coefficientPoint k L (IsLocalRing.closedPoint k) ∈ Set.range (project k) := by
  obtain ⟨w⟩ := ne
  obtain ⟨g, sq⟩ := fibre_cartesian k L
  refine ⟨g w, ?_⟩
  have h := congrArg (fun f => f w) sq.w
  simp only [Scheme.Hom.comp_apply] at h
  exact h.trans (congrArg (coefficientPoint k L) (Subsingleton.elim _ _))

/-- The image of the proper universal section contains all coefficient scheme points
once a principal dense set of rational triples cuts the ambient scheme nontrivially. -/
theorem project_surjective_of_general (k : Type u) [Field k] [Infinite k]
    (P : Coeff k) (nz : P ≠ 0) (hit : ∀ a : Index → k, eval a P ≠ 0 →
      Nonempty (sectionIdeal k (formsOfCoefficients a)).subscheme) :
    Function.Surjective (project k) := by
  classical
  intro y
  change y ∈ Set.range (project k)
  by_contra miss
  let U : (Space k).Opens :=
    ⟨(Set.range (project k))ᶜ, (project k).isClosedMap.isClosed_range.isOpen_compl⟩
  obtain ⟨_, ⟨Q, rfl⟩, hy, subset⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (show y ∈ U from miss) U.isOpen
  have nq : Q ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen 0 y).mp hy (Ideal.zero_mem _)
  have chooseEval : ∃ a : Index → k, eval a (P * Q) ≠ 0 := by
    by_contra! allZero
    exact (mul_ne_zero nz nq) (MvPolynomial.funext fun a => by simpa only [map_zero] using allZero a)
  obtain ⟨a, keep⟩ := chooseEval
  have pNe : eval a P ≠ 0 := fun h => keep (by rw [map_mul, h, zero_mul])
  have qNe : eval a Q ≠ 0 := fun h => keep (by rw [map_mul, h, mul_zero])
  have inQ : coefficientPoint k (formsOfCoefficients a) (IsLocalRing.closedPoint k) ∈
      (PrimeSpectrum.basicOpen Q : (Space k).Opens) := by
    apply (coefficientPoint_mem_basicOpen k (formsOfCoefficients a) Q).mpr
    rwa [specialize_coefficients]
  exact (subset inQ : coefficientPoint k (formsOfCoefficients a) (IsLocalRing.closedPoint k) ∈ U)
    (coefficient_in_image (formsOfCoefficients a) (hit a pNe))

/-- Surjectivity of the proper parameter map supplies a point of the literal
projective section after installing the coefficients in any extension field. -/
theorem section_nonempty_of_project_surjective (k : Type u) [Field k]
    (onto : Function.Surjective (project k)) {K : Type u} [Field K] [Algebra k K]
    (L : Fin 3 → Form K) : Nonempty (sectionIdeal K L).subscheme := by
  obtain ⟨g, sq⟩ := fibre_cartesian k L
  obtain ⟨x, hx⟩ := onto (coefficientPoint k L (IsLocalRing.closedPoint K))
  obtain ⟨w, _, _⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint K) hx
  exact ⟨w⟩

end
end FanoThreefolds.PanelE.GenusNine.Existence

