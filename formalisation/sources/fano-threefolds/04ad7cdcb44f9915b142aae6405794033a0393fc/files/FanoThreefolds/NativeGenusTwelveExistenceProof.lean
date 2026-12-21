import FanoThreefolds.NativeGenusTwelveExistenceTarget
import FanoThreefolds.NativeGenusTwelveExistenceRankOpen
import FanoThreefolds.NativeGenusTwelveExistenceFamilyOpen
import FanoThreefolds.NativeGenusTwelveConstructionProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Nonemptiness makes the smooth relative dimension the actual dimension
of the fibre. Apply the construction to its given closed immersion. -/
theorem fibre_conclusion {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (B : Net K) (adm : Admissible B) (hit : Nonempty (sectionIdeal B).subscheme)
    (smooth : SmoothOfRelativeDimension 3
      ((sectionIdeal B).subschemeι ≫ projToSpecCoeff K orderedDimension)) :
    FibreConclusion B := by
  let I := sectionIdeal B
  let s := I.subschemeι ≫ projToSpecCoeff K orderedDimension
  letI ne : Nonempty I.subscheme := hit
  letI sm : SmoothOfRelativeDimension 3 s := smooth
  have dim : topologicalKrullDim I.subscheme = 3 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3 s
  have ker : I.subschemeι.ker = I := Scheme.IdealSheafData.ker_subschemeι I
  exact ⟨adm,ne,dim,sm,genusTwelveConstructionStatement_proved.{u} K I.subscheme s
    I.subschemeι B adm rfl ker (SmoothOfRelativeDimension.smooth 3 s) dim⟩

/-- The same original-field tuple witnesses both geometric rank avoidance
and smooth nonempty three-dimensional fibres. -/
theorem genusTwelveExistenceStatement_proved : GenusTwelveExistenceStatement.{u} := by
  refine ⟨card_index,?_⟩
  intro k _ _ _
  obtain ⟨U,refU,good⟩ := smooth_open k
  refine ⟨rankOpen k ⊓ U,⟨referenceTuple k,reference_rank k,refU⟩,?_⟩
  intro K _ _ _ _ a inside
  obtain ⟨hit,sm⟩ := good K a inside.2
  exact fibre_conclusion (netOf a) (admissible_of_mem k a inside.1) hit sm

end FanoThreefolds.PanelE.GenusTwelve.Existence
