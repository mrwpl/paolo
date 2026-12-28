import RationalCurves.ConeJetFamily
import RationalCurves.ConeVelocityCover
import RationalCurves.ScaledTestEquations

/-! Refine the étale chart so that the cotangent frame, first line
frame and projective ambient forms are all present on the same open. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

structure Data.Chart (n r : ℕ) where
  c : Coordinates (π₁ d.equations) (seed d.equations) (toFields d.equations i) (n+1) (r+1)
  regular : c.base ≤ Pfaffian.splitOpen i r
  generator : Γ(M d.e,c.base)
  frame : IsFrame (M d.e) c.base generator
  l : Fin (d.N+1)
  ambient : (ProjectiveSpace d.N K).Opens
  affine : IsAffineOpen ambient
  standard : ambient ≤ Projective.D K l
  above : c.domain ≤ π₂ d.equations ⁻¹ᵁ (d.e.emb ⁻¹ᵁ ambient)
  split : Pfaffian.SplitFrame i (d.e.emb ⁻¹ᵁ ambient) r
  basis : BundleFrame (Omega (overField K X)) (d.e.emb ⁻¹ᵁ ambient) (Fin n)

theorem Data.cover (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    {x : X} (hx : x ∈ Pfaffian.splitOpen i r) :
    ∃ P : d.Chart n r, x ∈ P.c.base := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  obtain ⟨U,hxU,⟨F⟩⟩ := Pfaffian.mem_split.mp hx
  obtain ⟨W,hxW,⟨G⟩⟩ := omegaRank (overField K X) n x
  obtain ⟨l,A,ha,hxa,hl,h⟩ := Pfaffian.shrink_ambient d.e.emb
    (x := x) (U := U ⊓ W) ⟨hxU,hxW⟩
  obtain ⟨L,_,_,hxL,v,hv⟩ := exists_affine_frame_le (M d.e)
    (p := x) (U := ⊤) (by simp)
  have h₁ : seed d.equations x ∈ π₁ d.equations ⁻¹ᵁ L := by
    change π₁ d.equations (seed d.equations x) ∈ L
    rw [← Scheme.Hom.comp_apply,seed_left]
    exact hxL
  have h₂ : seed d.equations x ∈ π₂ d.equations ⁻¹ᵁ (d.e.emb ⁻¹ᵁ A) := by
    change π₂ d.equations (seed d.equations x) ∈ (d.e.emb ⁻¹ᵁ A)
    rw [← Scheme.Hom.comp_apply,seed_right]
    exact hxa
  obtain ⟨c,hc,hb,hd,_⟩ := charts d.equations i n hx
    (U := (π₁ d.equations ⁻¹ᵁ L) ⊓ (π₂ d.equations ⁻¹ᵁ (d.e.emb ⁻¹ᵁ A))) ⟨h₁,h₂⟩
  have hh : c.base ≤ L := by
    have hh' := c.section_mem.trans (Scheme.Hom.preimage_mono (seed d.equations)
      (hd.trans inf_le_left))
    rwa [← Scheme.Hom.comp_preimage,seed_left] at hh'
  exact ⟨⟨c,hb,_,hv.restrict hh,l,A,ha,hl,hd.trans inf_le_right,
    F.restrict (h.trans inf_le_left),G.restrict (h.trans inf_le_right)⟩,hc⟩

end Cone
end
end RationalCurves
