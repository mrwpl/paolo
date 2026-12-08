import FanoThreefolds.PanelEPointProjAtlasSectionAssembly

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointCover
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

/-- The complete anticanonical section space of a quotient of polynomial projective
space commutes with extension of the coefficient field. On each standard affine open
the equivalence restricts to the identified change of sections on that open. -/
theorem exists_atlasCompleteSectionsEquiv
    {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ)
    (F : ∀ b, polyGrading k n (d b)) (K : Type v) [Field K] [Algebra k K] :
    let G := extendForms d F (algebraMap k K)
    let s := atlasStructure d F
    let t := atlasStructure d G
    let A := atlasAnticanonical d F
    let B := atlasAnticanonical d G
    ∃ e : K ⊗[k] ↑(globalSectionsOverField k s A) ≃ₗ[K] ↑(globalSectionsOverField K t B),
      ∀ (c : K) (x : ↑(globalSectionsOverField k s A)) (i : Fin (n + 1)),
        sectionsOverFieldRestrict K t B (le_top : atlasOpen d G i ≤ ⊤) (e (c ⊗ₜ[k] x)) =
          (atlasLocalComparison d F K).piece i
            (c ⊗ₜ[k] sectionsOverFieldRestrict k s A (le_top : atlasOpen d F i ≤ ⊤) x) := by
  intro G s t A B
  exact exists_completeSectionsEquiv s t A B (atlasOpen d F) (atlasOpen d G)
    (iSup_subschemeChart_eq_top (atlasInclusion d F))
    (iSup_subschemeChart_eq_top (atlasInclusion d G)) (atlasLocalComparison d F K)

end FanoThreefolds.PanelE.PointProjAtlas
