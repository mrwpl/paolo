import FanoThreefolds.PanelEPointMappedChartDimension
import FanoThreefolds.PanelEPointProjAtlasGlobalRings

noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra chartAlgebra

variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ) (F : ∀ b, polyGrading k n (d b))

abbrev atlasAffineChart (i : Fin (n+1)) : (atlasScheme d F).affineOpens :=
  ⟨atlasOpen d F i, isAffineOpen_subschemeChart (atlasInclusion d F) i⟩

private theorem chartAlgebra_finiteType (i : Fin (n+1)) : Algebra.FiniteType k (chartSections d F i) :=
  (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin n) k ⧸ chartEquations d F i)).equiv
    (chartSectionsAlgEquiv d F i)

/-- Corresponding ideal sheaves on the two polynomial models have closed schemes
of the same dimension if their ideals agree under the actual chart coefficient maps. -/
theorem atlasIdeal_dimension_of_chart_extension (K : Type v) [Field K] [Algebra k K]
    (I : (atlasScheme d F).IdealSheafData)
    (J : (atlasScheme d (extendForms d F (algebraMap k K))).IdealSheafData)
    (mapped : ∀ i, (I.ideal (atlasAffineChart d F i)).map (chartCoeffMap d F K i) =
      J.ideal (atlasAffineChart d (extendForms d F (algebraMap k K)) i)) :
    topologicalKrullDim I.subscheme = topologicalKrullDim J.subscheme := by
  let G := extendForms d F (algebraMap k K)
  let U := atlasAffineChart d F
  let V := atlasAffineChart d G
  letI (i : Fin (n+1)) : Algebra k Γ(atlasScheme d F,(U i).1) := chartAlgebra d F i
  letI (i : Fin (n+1)) : Algebra.FiniteType k Γ(atlasScheme d F,(U i).1) := chartAlgebra_finiteType d F i
  exact pointBase_dimension_of_mapped_chart_ideals k K I J U V
    (iSup_subschemeChart_eq_top (atlasInclusion d F))
    (iSup_subschemeChart_eq_top (atlasInclusion d G))
    (fun i => (chartScalarExtension d F K i).toRingEquiv) (chartCoeffMap d F K)
    (fun _ => rfl) mapped

end FanoThreefolds.PanelE.PointProjAtlas
