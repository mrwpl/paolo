import RationalCurves.CoordinateBasis
import RationalCurves.UpstairsSplitCover

/-! Relative charts at the seed, with both bases and the two
invertibilities on an open neighbourhood of the section. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3400

theorem EtaleChart.cover {X S : Scheme.{u}} {p : X ⟶ S} (s : S ⟶ X)
    (e : s ≫ p = 𝟙 S) {V : X.Modules} {n r : ℕ}
    {i : V ⟶ dualSheaf (Omega p)} [SmoothOfRelativeDimension n p]
    {O : X.Opens} {D : S.Opens} {x : S}
    (hx : x ∈ D) (hx' : s x ∈ O) (h : s x ∈ splitOpen i r) :
    ∃ c : EtaleChart.Coordinates p s i n r, x ∈ c.base ∧ c.base ≤ D ∧ c.domain ≤ O := by
  obtain ⟨B,hB,⟨F⟩⟩ := mem_split.mp h
  obtain ⟨Y,hY,⟨G⟩⟩ := omegaRank p n (s x)
  obtain ⟨A,hA,ha,ha'⟩ := exists_isAffineOpen_mem_and_subset hx
  have hxa : s x ∈ p ⁻¹ᵁ A := by
    change x ∈ s ⁻¹ᵁ (p ⁻¹ᵁ A)
    rw [← Scheme.Hom.comp_preimage,e]
    exact ha
  obtain ⟨U,hU,hxU,hu⟩ := exists_isAffineOpen_mem_and_subset
    (x := s x) (U := (O ⊓ B) ⊓ (Y ⊓ p ⁻¹ᵁ A)) ⟨⟨hx',hB⟩,hY,hxa⟩
  obtain ⟨c,hc,hca,hcu⟩ := EtaleChart.adapt s e
    (G.restrict (hu.trans (inf_le_right.trans inf_le_left)))
    (F.restrict (hu.trans (inf_le_left.trans inf_le_right)))
    (hu.trans (inf_le_right.trans inf_le_right)) hA hU hxU
  exact ⟨c,hc,hca.trans ha',hcu.trans (hu.trans (inf_le_left.trans inf_le_left))⟩

namespace Cone

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))
  [V.IsQuasicoherent] [Mono i] {r : ℕ}

theorem charts (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    {x : X} (hx : x ∈ Pfaffian.splitOpen i r)
    {U : (punctured E).Opens} (hu : seed E x ∈ U) :
    ∃ c : EtaleChart.Coordinates (π₁ E) (seed E) (toFields E i) (n+1) (r+1),
      x ∈ c.base ∧ c.base ≤ Pfaffian.splitOpen i r ∧ c.domain ≤ U ∧
      c.domain ≤ π₂ E ⁻¹ᵁ Pfaffian.splitOpen i r := by
  have hp := relative_smooth E n
  have h : π₂ E (seed E x) ∈ Pfaffian.splitOpen i r := by
    rw [← Scheme.Hom.comp_apply,seed_right]
    exact hx
  obtain ⟨c,hc,hb,hd⟩ := EtaleChart.cover (n := n+1) (seed E) (seed_left E) hx
    (O := U ⊓ (π₂ E ⁻¹ᵁ Pfaffian.splitOpen i r)) ⟨hu,h⟩ (lifted_split E i h)
  exact ⟨c,hc,hb,hd.trans inf_le_left,hd.trans inf_le_right⟩

end Cone
end
end RationalCurves
