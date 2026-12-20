import FanoThreefolds.NativeGenusSixConstructionPolarizedTuples
import FanoThreefolds.NativeGenusSixConstructionSpecialFrame

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

variable {k : Type u} [Field k] [CharZero k] {ι : Type*}
variable (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)

/-- The actual direction projection pulls the hyperplane line back to the hyperplane
line on the quadric section and carries all seven individual direction coordinates. -/
theorem specialProjection_polarized :
    ∃ e : (Scheme.Modules.pullback (specialProjection G F hc)).obj
        (PanelG.RegularCut.cutTwist (dirIncl G) 1) ≅ PanelG.RegularCut.cutTwist (sheetIncl G F) 1,
      ∀ a : Fin 7, e.hom.app ⊤ (pullbackGlobalSections (specialProjection G F hc)
          (smallAmpleHyperplane (dirIncl G)) (smallAmplePivotSection (dirIncl G) a)) =
        smallAmplePivotSection (sheetIncl G F) a.succ := by
  let Y := (closedQuadrics G).subscheme
  let X := (closedQuadrics (fullForms G F)).subscheme
  let π : X ⟶ Y := specialProjection G F hc
  let H : Y.Modules := smallAmpleHyperplane (dirIncl G)
  let M : X.Modules := (Scheme.Modules.pullback π).obj H
  let N : X.Modules := smallAmpleHyperplane (sheetIncl G F)
  letI : Stacks.Ample.IsInvertibleModule Y H := smallAmpleHyperplane_invertible (dirIncl G)
  letI : Stacks.Ample.IsInvertibleModule X M :=
    Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback π H
  letI : Stacks.Ample.IsInvertibleModule X N := smallAmpleHyperplane_invertible (sheetIncl G F)
  let d : Fin 7 → Γ(H,⊤) := smallAmplePivotSection (dirIncl G)
  let s : Fin 7 → Γ(M,⊤) := fun a => pullbackGlobalSections π H (d a)
  let t : Fin 7 → Γ(N,⊤) := fun a => smallAmplePivotSection (sheetIncl G F) a.succ
  let U : Fin 7 → X.Opens := sheetChart G F
  have hs (a : Fin 7) : U a ≤ nvCover s a := by
    intro x hx
    have hx' : π x ∈ dirChart G a := (specialProjection_preimage G F hc a).ge hx
    have hy : π x ∈ Stacks.Ample.nonvanishingLocus H (d a) :=
      (Stacks.NonvanishingOpen.mem_nonvanishingOpen Y H (d a) (π x)).1
        ((smallAmplePivot_open (dirIncl G) a).le hx')
    exact (Stacks.NonvanishingOpen.mem_nonvanishingOpen X M (s a) x).2
      ((Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections π H (d a)).le hy)
  have ht (a : Fin 7) : U a ≤ nvCover t a := (smallAmplePivot_open (sheetIncl G F) a.succ).le
  exact iso_of_common_chart_ratios (n := 6) M N s t U (specialDirectionCover G F hc) hs ht
    (fun a b => coordRatio (sheetIncl G F) a.succ b.succ)
    (specialProjection_pulled_ratio G F hc) (specialProjection_sheet_ratio G F)

end FanoThreefolds.PanelE.GenusSix.DirectionChart
