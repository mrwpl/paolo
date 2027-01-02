import RationalCurves.JetAlgebra.AugmentationFiltration
import RationalCurves.JetAlgebra.CoherentSums
import RationalCurves.JetAlgebra.GlobalLinearPieces
import MiyaokaMori.Paper.S2WeightedJets.Intersection.DeformedJetAlgebraFiberAtZero_PartIso

/-! The numerical invariants of the actual augmentation associated graded.
This uses the finite filtration, not flat-family invariance or a numerical
assumption. Its zero fibre is the actual sum of augmentation quotients. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Scheme.GradedQCAlgebra
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

instance coherent_rees_zero_piece (S : C.toScheme.GradedQCAlgebra) (m : ℕ)
    [(S.part m).IsCoherent] :
    ((S.reesDeformation.restrictToLambda (0 : K)).part m).IsCoherent := by
  let Q := fun p : Fin (m+1) => cokernel (irrelevantPow.stepHom S p.val m)
  have : ∀ p, (Q p).IsCoherent := fun p => coherent_cokernel _
  let e := Classical.choice (reesDeformation_restrictToLambda_zero_part_iso (k := K) S m)
  exact MiyaokaMori.CoherentDevissage.isCoherent_of_iso e.symm

theorem augmentation_degree_zero (S : C.toScheme.GradedQCAlgebra) (m : ℕ)
    [(S.part m).IsCoherent] :
    coherentDegree C (S.part m) =
      coherentDegree C ((S.reesDeformation.restrictToLambda (0 : K)).part m) := by
  let Q := fun p : Fin (m+1) => cokernel (irrelevantPow.stepHom S p.val m)
  have : ∀ p, (Q p).IsCoherent := fun p => coherent_cokernel _
  let e := Classical.choice (reesDeformation_restrictToLambda_zero_part_iso (k := K) S m)
  rw [coherentDegree_iso C e, coherentDegree_sum]
  have h := augmentation_degree_sum C S m
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

theorem augmentation_rank_zero (S : C.toScheme.GradedQCAlgebra) (m : ℕ)
    [(S.part m).IsCoherent] :
    coherentRank (S.part m) =
      coherentRank ((S.reesDeformation.restrictToLambda (0 : K)).part m) := by
  let Q := fun p : Fin (m+1) => cokernel (irrelevantPow.stepHom S p.val m)
  have : ∀ p, (Q p).IsCoherent := fun p => coherent_cokernel _
  let e := Classical.choice (reesDeformation_restrictToLambda_zero_part_iso (k := K) S m)
  rw [coherentRank_iso e, coherentRank_sum]
  have h := augmentation_rank_sum C S m
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

variable (X : SmoothProjectiveVariety K) (f : C.toScheme ⟶ X.toScheme) [CharZero K]

instance coherent_full_symmetric_piece (k m : ℕ) :
    ((@Scheme.weightedSymAlgebra C.toScheme k (fun _ : Fin k => globalConeTangent X C f)
      (fun _ => (globalConeVectorBundle X C f).locallyFree)
      (fun _ => (globalConeVectorBundle X C f).isFiniteType)).part m).IsCoherent := by
  let e := Scheme.GradedQCAlgebra.partIso (Classical.choice (fullAugmentationRees_zero X C f k)) m
  have : (((fullJetAlgebra X C f k).reesDeformation.restrictToLambda (0 : K)).part m).IsCoherent :=
    coherent_rees_zero_piece C _ m
  have : (((deformedJetAlgebra (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k).restrictToLambda (0 : K)).part m).IsCoherent := this
  exact MiyaokaMori.CoherentDevissage.isCoherent_of_iso e

theorem globalJet_degree_symmetric (k m : ℕ) :
    coherentDegree C ((fullJetAlgebra X C f k).part m) =
      coherentDegree C ((@Scheme.weightedSymAlgebra C.toScheme k
        (fun _ : Fin k => globalConeTangent X C f)
        (fun _ => (globalConeVectorBundle X C f).locallyFree)
        (fun _ => (globalConeVectorBundle X C f).isFiniteType)).part m) := by
  rw [augmentation_degree_zero C]
  exact coherentDegree_iso C
    (Scheme.GradedQCAlgebra.partIso (Classical.choice (fullAugmentationRees_zero X C f k)) m)

theorem globalJet_rank_symmetric (k m : ℕ) :
    coherentRank ((fullJetAlgebra X C f k).part m) =
      coherentRank ((@Scheme.weightedSymAlgebra C.toScheme k
        (fun _ : Fin k => globalConeTangent X C f)
        (fun _ => (globalConeVectorBundle X C f).locallyFree)
        (fun _ => (globalConeVectorBundle X C f).isFiniteType)).part m) := by
  rw [augmentation_rank_zero C]
  exact coherentRank_iso
    (Scheme.GradedQCAlgebra.partIso (Classical.choice (fullAugmentationRees_zero X C f k)) m)

end
end RationalCurves.JetAlgebra
