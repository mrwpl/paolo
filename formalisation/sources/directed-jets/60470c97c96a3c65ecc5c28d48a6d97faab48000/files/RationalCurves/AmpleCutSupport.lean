import RationalCurves.AmpleSectionDimension
import MiyaokaMori.AlgebraicGeometry.Modules.Stalk.SupportPushforwardClosedImmersion

/-! Use the full structure sheaf of the cut, including multiplicities. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable {X : Scheme.{u}}

theorem cut_coherent [IsNoetherian X] (I : X.IdealSheafData) : (cutModule I).IsCoherent := by
  have hu := coherent_unit (X := I.subscheme)
  rw [← unit_eq_tensorUnit] at hu
  exact Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι
    (SheafOfModules.unit I.subscheme.ringCatSheaf)

theorem cut_support (I : X.IdealSheafData) : (cutModule I).support = Set.range I.subschemeι := by
  have e : Scheme.Modules.support (X := I.subscheme) (SheafOfModules.unit I.subscheme.ringCatSheaf)
      = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact (Divisors.LineGenericCoordinates.unitStalkLinearEquiv I.subscheme x).toEquiv.nontrivial_congr.mpr
      inferInstance
  unfold cutModule
  rw [support_pushforward_of_isClosedImmersion,e,Set.image_univ]

theorem cut_dimension (I : X.IdealSheafData) :
    topologicalKrullDim (cutModule I).support = topologicalKrullDim I.subscheme := by
  rw [cut_support]
  let e := I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm

end
end RationalCurves.Positivity
