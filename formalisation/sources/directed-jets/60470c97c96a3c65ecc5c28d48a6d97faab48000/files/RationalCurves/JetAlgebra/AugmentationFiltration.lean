import RationalCurves.JetAlgebra.CoherentFiltration
import RationalCurves.JetAlgebra.GlobalJetCharts
import MiyaokaMori.Paper.S2WeightedJets.Intersection.DeformedJetAlgebraSyzygy
import MiyaokaMori.Paper.S2WeightedJets.Intersection.DeformedJetAlgebra_Construction
import MiyaokaMori.AlgebraicGeometry.Proj.WeightedProj.LocallyWeightedPartFiniteType
import MiyaokaMori.Paper.S2WeightedJets.Charts.GradedPieceLocallyFree

/-! The finite augmentation filtration of the actual global jet algebra.
Coherence of each power is proved from its quasi-coherent image inclusion
into the coherent weight piece. The positive weights force the (m+1)-st
power in weight m to vanish, so the rank and coherent degree telescope.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Scheme.GradedQCAlgebra
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

instance coherent_augmentation_power {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (S : Y.GradedQCAlgebra) (p m : ℕ) [(S.part m).IsCoherent] :
    (S.irrelevantPow p m).1.IsCoherent := by
  have := S.irrelevantPow_isQuasicoherent p m
  have := S.mono_irrelevantPow p m
  exact isCoherent_of_mono (S.irrelevantPow p m).2

theorem augmentation_step_mono {Y : Scheme.{u}} (S : Y.GradedQCAlgebra) (p m : ℕ) :
    Mono (irrelevantPow.stepHom S p m) := by
  have := S.mono_irrelevantPow p m
  have : Mono (irrelevantPow.stepHom S p m ≫ (S.irrelevantPow p m).2) := by
    rw [irrelevantPow.stepHom_comp]
    exact S.mono_irrelevantPow (p+1) m
  exact mono_of_mono (irrelevantPow.stepHom S p m) (S.irrelevantPow p m).2

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

theorem augmentation_degree_sum (S : C.toScheme.GradedQCAlgebra) (m : ℕ) [(S.part m).IsCoherent] :
    coherentDegree C (S.part m) = ∑ p ∈ Finset.range (m+1),
      coherentDegree C (cokernel (irrelevantPow.stepHom S p m)) := by
  exact coherent_filtration_degree C (fun p => (S.irrelevantPow p m).1)
    (fun p => irrelevantPow.stepHom S p m) (fun p => augmentation_step_mono S p m)
    (m+1) (S.irrelevantPow_isZero_of_lt _ _ (Nat.lt_succ_self m))

theorem augmentation_rank_sum (S : C.toScheme.GradedQCAlgebra) (m : ℕ) [(S.part m).IsCoherent] :
    coherentRank (S.part m) = ∑ p ∈ Finset.range (m+1),
      coherentRank (cokernel (irrelevantPow.stepHom S p m)) := by
  exact coherent_filtration_rank C (fun p => (S.irrelevantPow p m).1)
    (fun p => irrelevantPow.stepHom S p m) (fun p => augmentation_step_mono S p m)
    (m+1) (S.irrelevantPow_isZero_of_lt _ _ (Nat.lt_succ_self m))

variable (X : SmoothProjectiveVariety K) (f : C.toScheme ⟶ X.toScheme)

theorem globalJetPiece_finiteType (k m : ℕ) :
    ((fullJetAlgebra X C f k).part m).IsFiniteType :=
  locallyWeighted_part_isFiniteType _
    (fun iq : ULift.{u} (Fin (fullJetDimension X + 1) × Fin k) => (iq.down.2 : ℕ) + 1)
    (fun _ => Nat.succ_pos _) (fullJetAlgebra_locallyWeightedPolynomial X C f k) m

theorem globalJetPiece_locallyFree (k m : ℕ) :
    ((fullJetAlgebra X C f k).part m).IsLocallyFree :=
  (gradedPiece_isLocallyFree (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) (fullConeSmoothOpen X C f) (fullConeSection_mem_smoothOpen X C f)
    (fullJetDimension X) k m).1

instance globalJetPiece_coherent (k m : ℕ) : ((fullJetAlgebra X C f k).part m).IsCoherent := by
  have := globalJetPiece_finiteType C X f k m
  have := globalJetPiece_locallyFree C X f k m
  exact AlgebraicGeometry.Scheme.Modules.isCoherent_of_isLocallyFree _

end
end RationalCurves.JetAlgebra
