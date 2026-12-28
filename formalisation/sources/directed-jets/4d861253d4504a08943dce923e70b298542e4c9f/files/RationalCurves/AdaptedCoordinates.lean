import RationalCurves.MinorNeighborhood

/-! Affine neighbourhoods adapted to a section and two systems of
differentials. The section lands in the chart on the entire smaller
base, not just at a chosen residue field. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian
universe u
namespace RationalCurves.EtaleChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {X S : Scheme.{u}} {p : X ⟶ S} {V : X.Modules}
  {U B : X.Opens} {A : S.Opens} {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)}

theorem around_section (s : S ⟶ X) (e : s ≫ p = 𝟙 S)
    (a : U ≤ p ⁻¹ᵁ A) (hA : IsAffineOpen A) (hU : IsAffineOpen U)
    {y : S} (hy : s y ∈ B) (h : B ≤ U) :
    ∃ (D : S.Opens) (W : X.Opens), y ∈ D ∧ D ≤ A ∧ W ≤ B ∧
      IsAffineOpen D ∧ IsAffineOpen W ∧ D ≤ s ⁻¹ᵁ W ∧ W ≤ p ⁻¹ᵁ D := by
  obtain ⟨Y,hY,hy',hyB⟩ := exists_isAffineOpen_mem_and_subset hy
  have h' : s ⁻¹ᵁ Y ≤ A := by
    have b := Scheme.Hom.preimage_mono s (hyB.trans (h.trans a))
    rwa [← Scheme.Hom.comp_preimage, e] at b
  obtain ⟨D,hD,hd,hd'⟩ := exists_isAffineOpen_mem_and_subset
    (x := y) (U := s ⁻¹ᵁ Y) hy'
  have hpb : IsPullback (𝟙 X) p p (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hw : IsAffineOpen (Y ⊓ p ⁻¹ᵁ D) :=
    Omega.isAffineOpen_inf_preimage_of_isPullback (𝟙 X) p p (𝟙 S)
      hpb hA hY hD (hyB.trans (h.trans a)) (hd'.trans h')
  refine ⟨D,_,hd,hd'.trans h',inf_le_left.trans hyB,hD,hw,?_,inf_le_right⟩
  refine le_inf hd' ?_
  change D ≤ s ⁻¹ᵁ (p ⁻¹ᵁ D)
  rw [← Scheme.Hom.comp_preimage, e]
  exact le_rfl

structure Coordinates (p : X ⟶ S) (s : S ⟶ X) (i : V ⟶ dualSheaf (Omega p)) (n r : ℕ) where
  base : S.Opens
  domain : X.Opens
  baseAffine : IsAffineOpen base
  affine : IsAffineOpen domain
  section_mem : base ≤ s ⁻¹ᵁ domain
  overBase : domain ≤ p ⁻¹ᵁ base
  forms : BundleFrame (Omega p) domain (Fin n)
  vectors : SplitFrame i domain r
  functions : Fin n → Γ(X,domain)
  selected : Fin r ↪ Fin n
  basis_unit : IsUnit (full forms functions)
  selected_unit : IsUnit (block vectors functions selected)

theorem adapt (s : S ⟶ X) (e : s ≫ p = 𝟙 S)
    (G : BundleFrame (Omega p) U (Fin n)) (F : SplitFrame i U r)
    (a : U ≤ p ⁻¹ᵁ A) (hA : IsAffineOpen A) (hU : IsAffineOpen U)
    {y : S} (hy : s y ∈ U) :
    ∃ c : Coordinates p s i n r, y ∈ c.base ∧ c.base ≤ A ∧ c.domain ≤ U := by
  obtain ⟨t,f,B,hB,hbu,m⟩ := neighborhood G F a hA hU hy
  obtain ⟨D,W,hd,hda,hwb,hD,hW,hs,hp⟩ := around_section s e a hA hU hB hbu
  let w := hwb.trans hbu
  obtain ⟨l,h⟩ := m hwb w
  exact ⟨⟨D,W,hD,hW,hs,hp,G.restrict w,F.restrict w,restriction w ∘ t,f,l,h⟩,hd,hda,w⟩

end
end RationalCurves.EtaleChart
