import RationalCurves.RegularRank
import RationalCurves.ProjectiveFractions

/-! The affine opens required by the actual velocity criterion cover
the entire inverse image of the regular locus. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] {X W : Scheme.{u}} {T V : X.Modules}
  {N r : ℕ} {i : V ⟶ dualSheaf T}

theorem shrink_ambient (j : X ⟶ ProjectiveSpace N K) [IsClosedImmersion j]
    {U : X.Opens} {x : X} (h : x ∈ U) :
    ∃ (l : Fin (N+1)) (A : (ProjectiveSpace N K).Opens), IsAffineOpen A ∧
      j x ∈ A ∧ A ≤ Projective.D K l ∧ j ⁻¹ᵁ A ≤ U := by
  obtain ⟨l,hl⟩ := Projective.coordinate_cover (j.base x)
  obtain ⟨O,hO,e⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
  let B : (ProjectiveSpace N K).Opens := ⟨O,hO⟩
  have hx : j x ∈ B := show x ∈ j.base ⁻¹' O from e.symm ▸ h
  obtain ⟨A,hA,hx',ha⟩ := exists_isAffineOpen_mem_and_subset
    (x := j x) (U := Projective.D K l ⊓ B) ⟨hl,hx⟩
  refine ⟨l,A,hA,hx',ha.trans inf_le_left,fun y hy => ?_⟩
  have ht : y ∈ j.base ⁻¹' O := (ha hy).2
  exact e.le ht

theorem affine_cover (j : X ⟶ ProjectiveSpace N K) [IsClosedImmersion j]
    (g : W ⟶ X) (w : W) (h : g w ∈ splitOpen i r) {O : W.Opens} (hw : w ∈ O) :
    ∃ (U : X.Opens) (l : Fin (N+1)) (A : (ProjectiveSpace N K).Opens) (B : W.Opens),
      Nonempty (SplitFrame i U r) ∧ IsAffineOpen A ∧ A ≤ Projective.D K l ∧
      j ⁻¹ᵁ A ≤ U ∧ IsAffineOpen B ∧ w ∈ B ∧ B ≤ O ∧ B ≤ g ⁻¹ᵁ (j ⁻¹ᵁ A) := by
  obtain ⟨U,hU,F⟩ := mem_split.mp h
  obtain ⟨l,A,hA,hx,hl,ha⟩ := shrink_ambient j hU
  obtain ⟨B,hB,hb,hle⟩ := exists_isAffineOpen_mem_and_subset
    (x := w) (U := O ⊓ (g ⁻¹ᵁ (j ⁻¹ᵁ A))) ⟨hw,hx⟩
  exact ⟨U,l,A,B,F,hA,hl,ha,hB,hb,hle.trans inf_le_left,hle.trans inf_le_right⟩

end
end RationalCurves.Pfaffian
