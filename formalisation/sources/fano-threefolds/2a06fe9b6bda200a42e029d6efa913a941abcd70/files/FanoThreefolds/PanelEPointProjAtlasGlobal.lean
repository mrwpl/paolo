import FanoThreefolds.PanelEPointProjAtlasEquationWedgeLaw

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointCover

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
variable {k : Type u} [Field k] {n m : ℕ}
  (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
/-- The complete anticanonical sections of the projective quotient after extending
its homogeneous equations to another field, in an independent universe. Evaluation
on each standard chart agrees on every triple of original affine differentials. -/
theorem completeAnticanonicalSections_of_equations :
    let G := extendForms d F (algebraMap k K)
    let s := atlasStructure d F
    let t := atlasStructure d G
    let A := atlasAnticanonical d F
    let B := atlasAnticanonical d G
    ∃ E : K ⊗[k] ↑(globalSectionsOverField k s A) ≃ₗ[K] ↑(globalSectionsOverField K t B),
      ∀ (c : K) (x : ↑(globalSectionsOverField k s A)) (i : Fin (n+1)) (a : Fin 3 → chartSections d F i),
      actualDualCoordinates t (atlasOpen d G i) (isAffineOpen_subschemeChart (atlasInclusion d G) i)
        (sectionsOverFieldRestrict K t B (le_top : atlasOpen d G i ≤ ⊤) (E (c ⊗ₜ[k] x)))
        (exteriorPower.ιMulti (chartSections d G i) 3 fun q =>
          CommRingCat.KaehlerDifferential.d (f := openCoeffHom t (atlasOpen d G i))
            (chartCoeffMap d F K i (a q))) =
      openCoeffHom t (atlasOpen d G i) c * chartCoeffMap d F K i
        (actualDualCoordinates s (atlasOpen d F i) (isAffineOpen_subschemeChart (atlasInclusion d F) i)
          (sectionsOverFieldRestrict k s A (le_top : atlasOpen d F i ≤ ⊤) x)
          (exteriorPower.ιMulti (chartSections d F i) 3 fun q =>
            CommRingCat.KaehlerDifferential.d (f := openCoeffHom s (atlasOpen d F i)) (a q))) := by
  intro G s t A B
  exact completeWedgeLaw_of_equations d F K

end FanoThreefolds.PanelE.PointProjAtlas
