import Negativity.ProjectivitySemanticNonvanishing
import Negativity.ProjectivitySemanticSheafCriterion

/-! On a normal scheme, the projective-morphism interface's Cartier
criterion is equivalent to affine nonvanishing loci of genuine sections of
the associated invertible sheaves O(nA). This does not yet identify those
sheaves with abstract tensor powers in a category of line bundles. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.isNonvanishingAt_iff_baseMem_and_local_coefficient_unit
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) {A : QWeilDivisor Y} (P : CartierPresentation A)
    (n : ℕ) (g : Y.functionField) (hg : g ≠ 0)
    (V : X.Opens) (z : Y) :
    IsNonvanishingAt f A n g V z ↔
      f.base z ∈ V ∧ IsRegularUnitAt (g * (P.equation z) ^ n) z := by
  constructor
  · intro h
    have hnv := h
    obtain ⟨U, hzU, hUV, _⟩ := h
    have hzV : f.base z ∈ V := hUV hzU
    exact ⟨hzV, (P.isNonvanishingAt_iff_local_coefficient_unit
      hnormal f n g hg V z hzV).mp hnv⟩
  · rintro ⟨hzV, hunit⟩
    exact (P.isNonvanishingAt_iff_local_coefficient_unit
      hnormal f n g hg V z hzV).mpr hunit

/-- A relative affine-section cover criterion expressed using actual
sections of the associated sheaf `O(nA)` and their local unit generators. -/
def IsRelativelyAmpleAssociatedSheaf
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) {A : QWeilDivisor Y} (P : CartierPresentation A) : Prop :=
  ∀ V : X.Opens, IsAffineOpen V → ∀ y : Y, ∀ hyV : f.base y ∈ V,
    let U := f ⁻¹ᵁ V
    letI : Nonempty U := ⟨⟨y, hyV⟩⟩
    ∃ n : ℕ, 0 < n ∧
      ∃ s : Γ((P.nsmul n).associatedModuleSheaf, U),
        let g := meromorphicSectionValue Y U s.1
        g ≠ 0 ∧ ∃ W : Y.Opens, IsAffineOpen W ∧ y ∈ W ∧
          ∀ z : Y, z ∈ W ↔
            f.base z ∈ V ∧ IsRegularUnitAt (g * (P.equation z) ^ n) z

theorem CartierPresentation.isRelativelyAmpleCartier_iff_associatedSheaf
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) {A : QWeilDivisor Y} (P : CartierPresentation A) :
    IsRelativelyAmpleCartier f A ↔ IsRelativelyAmpleAssociatedSheaf f P := by
  constructor
  · intro h V hV y hyV
    let U : Y.Opens := f ⁻¹ᵁ V
    letI : Nonempty U := ⟨⟨y, hyV⟩⟩
    obtain ⟨n, hn, g, hg, hsection, W, hWa, hyW, hW⟩ := h V hV y hyV
    have hsectionU : ∀ z : Y, z ∈ U → 0 ≤ sectionOrder A n g z := by
      intro z hzU
      exact hsection z hzU
    obtain ⟨s, hsval⟩ := P.exists_associatedSheaf_section_of_sectionOrder_nonneg
      hnormal n g hg U hsectionU
    refine ⟨n, hn, s, ?_, W, hWa, hyW, ?_⟩
    · rw [hsval]
      exact hg
    intro z
    rw [hsval]
    exact (hW z).trans
      (P.isNonvanishingAt_iff_baseMem_and_local_coefficient_unit
        hnormal f n g hg V z)
  · intro h V hV y hyV
    let U : Y.Opens := f ⁻¹ᵁ V
    letI : Nonempty U := ⟨⟨y, hyV⟩⟩
    obtain ⟨n, hn, s, hg, W, hWa, hyW, hW⟩ := h V hV y hyV
    let g : Y.functionField := meromorphicSectionValue Y U s.1
    have hsMem : s.1 ∈ (P.nsmul n).meromorphicSectionsSubmodule U := by
      classical
      have hs := s.2
      change s.1 ∈ (if h : Nonempty U then
        letI := h
        (P.nsmul n).meromorphicSectionsSubmodule U else ⊤) at hs
      split_ifs at hs
      exact hs
    have hsEq : meromorphicSectionOfValue Y U g = s.1 := by
      apply meromorphicSectionValue_injective Y U
      simp [g]
    have hsection : ∀ z : Y, z ∈ U → 0 ≤ sectionOrder A n g z :=
      (P.meromorphicSectionOfValue_mem_nsmulSubmodule_iff
        hnormal n g hg U).mp (hsEq ▸ hsMem)
    refine ⟨n, hn, g, hg, ?_, W, hWa, hyW, ?_⟩
    · intro z hzV
      exact hsection z hzV
    intro z
    exact (hW z).trans
      (P.isNonvanishingAt_iff_baseMem_and_local_coefficient_unit
        hnormal f n g hg V z).symm

end Negativity
