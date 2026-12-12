import FanoThreefolds.NativeGenusSevenConstructionChartPresentation
import StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.ChartBasicOpen

open AlgebraicGeometry Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the chart with pivot `a`, the locus where the spin coordinate `b`
also gives a chart is the nonvanishing open of the actual function `X_b/X_a`. -/
theorem schemeCoordinates_overlap (k : Type u) [Field k] (a b : Fin 16) :
    subschemeChart (spinorIdeal k).subschemeι a ⊓ subschemeChart (spinorIdeal k).subschemeι b =
      (spinorIdeal k).subscheme.basicOpen (schemeCoordinates k a b) := by
  let j := (spinorIdeal k).subschemeι
  let G := polyGrading k 15
  have hb₁ : MvPolynomial.X b ∈ G 1 := X_mem_degree_one k b
  have hb : MvPolynomial.X b ∈ G (1 • 1) := by simpa only [one_smul] using hb₁
  change subschemeChart j a ⊓ subschemeChart j b =
    (spinorIdeal k).subscheme.basicOpen (j.app _
      (sectionsChartEquiv k a (dehomCoeff k a (MvPolynomial.X b))))
  rw [← Scheme.preimage_basicOpen, sectionsChartEquiv_dehomCoeff k a 1 (MvPolynomial.X b) hb]
  calc
    _ = j ⁻¹ᵁ (Proj.basicOpen G (MvPolynomial.X a) ⊓ Proj.basicOpen G (MvPolynomial.X b)) :=
      (TopologicalSpace.Opens.ext Set.preimage_inter).symm
    _ = _ := congrArg (fun U => j ⁻¹ᵁ U)
      (Stacks.ProjChartBasicOpen.basicOpen_awayToSection_mk
        G (X_mem_degree_one k a) Nat.one_pos 1 (MvPolynomial.X b) hb).symm

end FanoThreefolds.PanelE.GenusSeven.Spinor
