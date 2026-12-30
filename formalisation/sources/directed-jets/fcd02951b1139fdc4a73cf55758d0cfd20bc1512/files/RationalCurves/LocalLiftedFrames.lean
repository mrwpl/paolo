import RationalCurves.PullbackLocalFrames
import RationalCurves.UpstairsRanks

/-! Frames above a regular chart of the second factor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem Radial.Sequence.cover_at {Y : Scheme.{u}} {E V : Y.Modules}
    (S : Radial.Sequence E V) {d : ℕ} {x : Y} {U : Y.Opens}
    (hU : x ∈ U) (b : BundleFrame V U (Fin d)) :
    ∃ A : Y.Opens, x ∈ A ∧ A ≤ U ∧ Nonempty (S.Chart A d) := by
  have hp : Epi S.p := S.exact.epi_g
  choose W hW hx v hv using fun j : Fin d =>
    (epi_iff_locally_surjective_sections S.p).mp hp U (b.basis U le_rfl j) x hU
  let A := U ⊓ ⨅ j, W j
  have hA : A ≤ U := inf_le_left
  have hw (j) : A ≤ W j := inf_le_right.trans (iInf_le W j)
  have hX : x ∈ A := by
    refine ⟨hU, ?_⟩
    change x ∈ ((⨅ j, W j : Y.Opens) : Set Y)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hx
  refine ⟨A,hX,hA,⟨⟨b.restrict hA,fun j => E.res (hw j) (v j),?_⟩⟩⟩
  intro j
  change S.p.app A (E.res _ _) = b.basis A hA j
  rw [Pfaffian.res_apply, hv]
  change V.res (hw j) (V.res (hW j) (b.basis U le_rfl j)) = _
  rw [V.res_res, b.compat]

namespace Cone

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))

def above : Radial.Sequence (upstairs E i) ((Scheme.Modules.pullback (π₂ E)).obj V) :=
  let s := ShortComplex.kernelSequence (projection E i)
  sectionLine s.f s.g s.zero (radial_sequence E i) (radialLine E i)

theorem local_rank {U : X.Opens} {x : punctured E} {r : ℕ} (hx : π₂ E x ∈ U)
    (b : BundleFrame V U (Fin r)) :
    ∃ A : (punctured E).Opens, x ∈ A ∧ A ≤ π₂ E ⁻¹ᵁ U ∧ RankOn (upstairs E i) A (r+1) := by
  have h : RankOn V U r := ⟨b⟩
  obtain ⟨c⟩ := h.pull (π₂ E)
  obtain ⟨A,ha,hle,⟨t⟩⟩ := (above E i).cover_at (x := x) hx c
  exact ⟨A,ha,hle,⟨t.total⟩⟩

end Cone
end
end RationalCurves
