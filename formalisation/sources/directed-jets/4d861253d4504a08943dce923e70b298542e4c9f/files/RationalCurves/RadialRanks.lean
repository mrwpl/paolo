import RationalCurves.RadialExtension
import RationalCurves.RadialSheafDeterminant
import RationalCurves.GeometricRank

/-! Rank and determinant of the actual lifted distribution at the
distinguished section, as sheaves on the regular open. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))
  {U : X.Opens} {d k : ℕ} (h : BundleRank ((Scheme.Modules.pullback U.ι).obj V) d)

def sequenceOver (h : BundleRank ((Scheme.Modules.pullback U.ι).obj V) d) :
    Radial.Sequence (extension E i U) ((Scheme.Modules.pullback U.ι).obj V) :=
  have := h.lf
  have := h.ft
  ⟨radialInclusion E i U, restrictedProjection E i U, compose_zero E i U, extension_exact E i U⟩

include h in
theorem extension_rank : BundleRank (extension E i U) (d+1) :=
  (sequenceOver E i h).rank h

def extension_det (h : BundleRank ((Scheme.Modules.pullback U.ι).obj V) d) :
    moduleExteriorPower U.toScheme (extension E i U) (d+1) ≅
      moduleExteriorPower U.toScheme ((Scheme.Modules.pullback U.ι).obj V) d :=
  (sequenceOver E i h).det h

def extension_weighted (h : BundleRank ((Scheme.Modules.pullback U.ι).obj V) d)
    [NeZero k] (W : Weights k) (m : ℕ) :
    moduleExteriorPower U.toScheme (W.weightedSheaf (extension E i U) (d+1) m) (W.count (d+1) m) ≅
      moduleNegativePower (moduleExteriorPower U.toScheme ((Scheme.Modules.pullback U.ι).obj V) d)
        (W.exponent (d+1) m) :=
  (sequenceOver E i h).weighted h W m

end
end RationalCurves.Cone
