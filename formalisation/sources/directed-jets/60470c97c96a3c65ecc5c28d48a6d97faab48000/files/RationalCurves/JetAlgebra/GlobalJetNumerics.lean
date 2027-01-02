import RationalCurves.JetAlgebra.SymmetricSheaf
import RationalCurves.JetAlgebra.AugmentationNumerics
import RationalCurves.JetAlgebra.ConeTangentComparison
import RationalCurves.JetAlgebra.JetSeries
import RationalCurves.SheafDeterminant

/-! Exact rank and degree formulas, and convergent series, for the actual
global graded jet algebra. The proof passes through its finite augmentation
filtration and actual symmetric zero fibre, then through the checked
coframe comparison and monomial determinant. No comparison is inferred
merely from equality of ranks. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)
  (E : VectorBundle C.toVariety) (k : ℕ) [NeZero k] [NeZero E.rank] (m : ℕ)

local instance : E.toModules.IsLocallyFree := E.locallyFree
local instance : E.toModules.IsFiniteType := E.isFiniteType
local instance : IsProper (curveBase C).toBase := C.isProper
local instance : IsNoetherian C.toScheme := properFieldScheme_isNoetherian (curveBase C).toBase

def symmetricTensorBundle : VectorBundle C.toVariety :=
  let hr := (Weights.jet k).weightedRank m
    (ofStalkRank (M := E.toModules) E.rankAtStalk_eq)
  { toModules := (Weights.jet k).weightedSheaf E.toModules E.rank m
    rank := (Weights.jet k).count E.rank m
    locallyFree := hr.lf
    isFiniteType := hr.ft
    rankAtStalk_eq := hr.stalk }

abbrev symmetricBundleAlgebra :=
  @Scheme.weightedSymAlgebra C.toScheme k (fun _ : Fin k => E.toModules)
    (fun _ => E.locallyFree) (fun _ => E.isFiniteType)

def symmetricBundleIso : (symmetricTensorBundle C E k m).toModules ≅
    (symmetricBundleAlgebra C E k).part m := by
  have : E.toModules.IsLocallyFree := E.locallyFree
  have : E.toModules.IsFiniteType := E.isFiniteType
  exact Symmetric.tensorIso E.toModules k E.rank m (ofStalkRank E.rankAtStalk_eq)

instance coherent_symmetric_bundle_piece : ((symmetricBundleAlgebra C E k).part m).IsCoherent := by
  exact MiyaokaMori.CoherentDevissage.isCoherent_of_iso (symmetricBundleIso C E k m)

theorem symmetricTensor_degree : VectorBundle.degree (symmetricTensorBundle C E k m) =
    -((Weights.jet k).exponent E.rank m : ℤ) * VectorBundle.degree E := by
  have : (moduleExteriorPower C.toScheme
      ((Weights.jet k).weightedSheaf E.toModules E.rank m)
      ((Weights.jet k).count E.rank m)).IsLineBundle :=
    inferInstanceAs ((symmetricTensorBundle C E k m).det.toModules.IsLineBundle)
  have : (moduleExteriorPower C.toScheme E.toModules E.rank).IsLineBundle :=
    inferInstanceAs (E.det.toModules.IsLineBundle)
  rw [← vector_degree_via_section C (symmetricTensorBundle C E k m)]
  change CurveDegree.deg (curveBase C) (le_of_eq C.dim_one)
    (moduleExteriorPower C.toScheme ((Weights.jet k).weightedSheaf E.toModules E.rank m)
      ((Weights.jet k).count E.rank m)) = _
  rw [CurveDegree.congr _ _ _ _ ((Weights.jet k).sheafDeterminant m
    (ofStalkRank (M := E.toModules) E.rankAtStalk_eq))]
  exact negative_det_degree C E _

theorem symmetric_bundle_rank : coherentRank ((symmetricBundleAlgebra C E k).part m) =
    (Weights.jet k).count E.rank m :=
  (coherentRank_iso (symmetricBundleIso C E k m)).symm.trans
    (coherentRank_vector C (symmetricTensorBundle C E k m))

theorem symmetric_bundle_degree : coherentDegree C ((symmetricBundleAlgebra C E k).part m) =
    -((Weights.jet k).exponent E.rank m : ℤ) * VectorBundle.degree E := by
  rw [← coherentDegree_iso C (symmetricBundleIso C E k m), coherentDegree_vector,
    symmetricTensor_degree]

variable (X : SmoothProjectiveVariety K) (f : C.toScheme ⟶ X.toScheme) [CharZero K]

local instance : NeZero (globalConeVectorBundle X C f).rank := by
  change NeZero (fullJetDimension X+1)
  infer_instance

theorem globalJet_rank_formula : coherentRank ((fullJetAlgebra X C f k).part m) =
    (Weights.jet k).count (fullJetDimension X+1) m := by
  rw [globalJet_rank_symmetric C X f k m]
  exact symmetric_bundle_rank C (globalConeVectorBundle X C f) k m

theorem globalJet_degree_formula : coherentDegree C ((fullJetAlgebra X C f k).part m) =
    -((Weights.jet k).exponent (fullJetDimension X+1) m : ℤ) *
      VectorBundle.degree (fullConeVectorBundle X C f) := by
  rw [globalJet_degree_symmetric C X f k m]
  change coherentDegree C ((symmetricBundleAlgebra C (globalConeVectorBundle X C f) k).part m) = _
  rw [symmetric_bundle_degree, globalCone_degree]
  rfl

theorem globalJet_rank_eq_full : coherentRank ((fullJetAlgebra X C f k).part m) =
    (fullJetVectorBundle X C f k m).rank := globalJet_rank_formula C k m X f

theorem globalJet_degree_eq_full : coherentDegree C ((fullJetAlgebra X C f k).part m) =
    VectorBundle.degree (fullJetVectorBundle X C f k m) := by
  rw [globalJet_degree_formula, fullJet_degree]

theorem globalJet_rank_series {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => (coherentRank ((fullJetAlgebra X C f k).part m) : ℝ)*z^m)
      (rankSeriesValue (Weights.jet k) (fullJetDimension X+1) z) := by
  simpa only [globalJet_rank_eq_full] using fullJet_rank_series X C f k hz hz1

theorem globalJet_weighted_rank_series {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => (m : ℝ)*(coherentRank ((fullJetAlgebra X C f k).part m) : ℝ)*z^m)
      (rankSeriesValue (Weights.jet k) (fullJetDimension X+1) z *
        (fullJetDimension X+1) * rankPole k z) := by
  simpa only [globalJet_rank_eq_full] using fullJet_weighted_rank_series X C f k hz hz1

theorem globalJet_degree_series {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => (coherentDegree C ((fullJetAlgebra X C f k).part m) : ℝ)*z^m)
      (-(VectorBundle.degree (fullConeVectorBundle X C f) : ℝ) *
        rankSeriesValue (Weights.jet k) (fullJetDimension X+1) z * degreePole k z) := by
  simpa only [globalJet_degree_eq_full] using fullJet_degree_series X C f k hz hz1

end
end RationalCurves.JetAlgebra
