import RationalCurves.LiftIsSplit
import RationalCurves.LocalLiftedFrames
import RationalCurves.ConeVelocityCover
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.RelativeDifferentialsLocallyFree

/-! On the punctured cone, the lifted sheaf of directions is a genuine
subbundle over every regular point of the second projection. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

theorem framesAround {X : Scheme.{u}} (T : X.Modules)
    [T.IsLocallyFree] [T.IsFiniteType] (x : X) :
    ∃ (A : X.Opens) (n : ℕ), x ∈ A ∧ RankOn T A n := by
  obtain ⟨A,I,hI,e,hx,he⟩ := MiyaokaMori.DualPullback.exists_frame T x
  exact ⟨A,_,hx,⟨(ofFrame he).reindex (Fintype.equivFin I)⟩⟩

theorem omegaRank {X S : Scheme.{u}} (p : X ⟶ S) (n : ℕ)
    [SmoothOfRelativeDimension n p] : BundleRank (Omega p) n :=
  have := SmoothOfRelativeDimension.smooth n p
  have := Omega_isFiniteType p
  have := isLocallyFree_omega_of_smooth p
  ofStalkRank (rankAtStalk_omega_of_smoothOfRelativeDimension n p)

namespace Cone
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))
  [V.IsQuasicoherent] [Mono i] {r : ℕ}

theorem lifted_split {y : punctured E} (hy : π₂ E y ∈ Pfaffian.splitOpen i r) :
    y ∈ Pfaffian.splitOpen (toFields E i) (r+1) := by
  have := smooth_τ E
  let p := overField K X
  let T := Tangent.target p p (τ E)
  have := Tangent.target_lf p p (τ E)
  have := Tangent.target_ft p p (τ E)
  have : Smooth (π₁ E) := by unfold π₁; infer_instance
  have := Omega_isFiniteType (π₁ E)
  have := isLocallyFree_omega_of_smooth (π₁ E)
  obtain ⟨U,hU,⟨c⟩⟩ := Pfaffian.mem_split.mp hy
  obtain ⟨U',hU',hu,hu'⟩ := exists_isAffineOpen_mem_and_subset hU
  obtain ⟨A,ha,hle,⟨b⟩⟩ := local_rank E i hu (c.fields.restrict hu')
  obtain ⟨B,_,hb,⟨f⟩⟩ := framesAround T y
  obtain ⟨D,_,hd,⟨g⟩⟩ := framesAround (Omega (π₁ E)) y
  obtain ⟨W,hw,hx,h⟩ := exists_isAffineOpen_mem_and_subset
    (x := y) (U := A ⊓ (B ⊓ D)) ⟨ha,hb,hd⟩
  have v : W ≤ A := h.trans inf_le_left
  letI : Module.Free Γ(punctured E,W) Γ(T,W) :=
    Module.Free.of_basis (f.basis W (h.trans (inf_le_right.trans inf_le_left)))
  have hs := Tangent.upstairs_splits p p (τ E) (c.restrict hu') hU' hw (v.trans hle)
  exact Pfaffian.mem_split.mpr ⟨W,hx,Pfaffian.of_split
    (g.restrict (h.trans (inf_le_right.trans inf_le_right))) (b.restrict v) hs⟩

end Cone
end
end RationalCurves
