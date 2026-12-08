import FanoThreefolds.CubicFiberProof
import FanoThreefolds.CubicFamilyFermat
import FanoThreefolds.Cubic
import FanoThreefolds.CubicIndex
import FanoThreefolds.CubicPicard
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section
variable (k : Type u) [Field k]

/-- The relative Cartier cubic in the relative projective four-space has
equidimensional three-dimensional fibres at all parameters it meets. -/
theorem universalProjection_relativeDimension :
    RelativeDimension (universalProjection k) 3 := by
  let p := secondProjection k
  letI : SmoothOfRelativeDimension 4 (projToSpecCoeff k 4) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 4
  letI : SmoothOfRelativeDimension 4 p :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 4).of_isPullback
      (IsPullback.of_hasPullback (projToSpecCoeff k 4) (coefficientStructure k)) inferInstance
  letI : Smooth p := SmoothOfRelativeDimension.smooth 4 p
  have hp : RelativeDimension p 4 :=
    relativeDimension_of_open_square (𝟙 _) p p (𝟙 _) (by simp) fun x =>
      fiberDimensionAt_eq_of_smoothOfRelativeDimension p 4 x
  exact relativeDimension_of_isRelativeEffectiveCartierDivisor p 3 hp
    (universalIdeal k) (universalRelativeCartier k)

theorem smoothDimension_over_fullSmoothParameterOpen :
    SmoothOfRelativeDimension 3 (universalProjection k ∣_ fullSmoothParameterOpen k) := by
  let f := universalProjection k
  let U := fullSmoothParameterOpen k
  letI : Smooth (f ∣_ U) := smooth_over_fullSmoothParameterOpen k
  apply Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq (f ∣_ U) 3
  intro z
  rw [fiberDimensionAt_eq_of_open_square (f ⁻¹ᵁ U).ι f (f ∣_ U) U.ι
    (morphismRestrict_ι f U).symm z]
  exact topologicalKrullDimAt_fiber_eq_of_relativeDimension f ⊤ 3
    (RelativeDimension.comp_isOpenImmersion (⊤ : (universalScheme k).Opens).ι f
      (universalProjection_relativeDimension k)) _ trivial

variable {K : Type u} [Field K] [Algebra k K]

theorem parameter_mem_smooth_iff (F : polyGrading K 4 3) (a : CoefficientIndex)
    (ha : coefficientTuple K F a ≠ 0) :
    parameterPoint k K F a ha (IsLocalRing.closedPoint K) ∈ fullSmoothParameterOpen k ↔
      Smooth ((cubicIdeal K F).subschemeι ≫ projToSpecCoeff K 4) := by
  letI : Flat (universalProjection k) := universalProjection_flat k
  obtain ⟨_, m, sq, _, _⟩ := prescribedPolynomialFiber k K F a ha
  have : LocallyOfFinitePresentation ((cubicIdeal K F).subschemeι ≫ projToSpecCoeff K 4) :=
    locallyOfFinitePresentation_isStableUnderBaseChange.of_isPullback sq
      (universalProjection_locallyOfFinitePresentation k)
  exact mem_parameter_open_iff_smooth_fiber k _ m _ sq

theorem invariants_of_parameter_mem [CharZero k] [IsAlgClosed K]
    (F : polyGrading K 4 3) (nonzero : F.val ≠ 0) (a : CoefficientIndex)
    (ha : coefficientTuple K F a ≠ 0)
    (mem : parameterPoint k K F a ha (IsLocalRing.closedPoint K) ∈ fullSmoothParameterOpen k) :
    FiberInvariants F := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let j := (cubicIdeal K F).subschemeι
  have ideal : j.ker = cubicIdeal K F := Scheme.IdealSheafData.ker_subschemeι _
  have smooth := (parameter_mem_smooth_iff k F a ha).mp mem
  exact ⟨cubicThreefoldStatement_proved K _ j F nonzero ideal smooth,
    cubicPicardGroupStatement_proved K _ j F nonzero ideal smooth,
    cubicPicardNumberStatement_proved K _ j F nonzero ideal smooth,
    cubicIndexTwoStatement_proved K _ j F nonzero ideal smooth⟩

/-- The universal polarized projective cubic specializes to the supplied equation
up to scalar; its full smooth locus contains the Fermat point. -/
theorem cubicParameterFamilyStatement_proved : CubicParameterFamilyStatement.{u} := by
  intro k _ _ _
  refine ⟨fullSmoothParameterOpen k, ?_, smoothDimension_over_fullSmoothParameterOpen k,
    inferInstance, ?_⟩
  · let F := fermatEquation k
    obtain ⟨a, ha⟩ := exists_nonzero_coefficient F (fermatEquation_ne_zero k)
    exact ⟨F, a, ha, (parameter_mem_smooth_iff k F a ha).mpr (fermatEquation_smooth k)⟩
  · intro K _ _ F nonzero
    refine ⟨exists_nonzero_coefficient F nonzero, ?_⟩
    intro a ha
    refine ⟨prescribedPolynomialFiber k K F a ha, parameter_mem_smooth_iff k F a ha,
      ?_, ?_⟩
    · intro _ mem
      exact invariants_of_parameter_mem k F nonzero a ha mem
    · intro G b hb c same
      exact parameterPoint_rescale (k := k) G F c same b a hb ha

end
end FanoThreefolds.PanelB.CubicFamily
