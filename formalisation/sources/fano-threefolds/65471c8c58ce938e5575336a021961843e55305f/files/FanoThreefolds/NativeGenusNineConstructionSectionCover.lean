import FanoThreefolds.NativeGenusNineConstructionAffineCover
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem cover_of_factor {P Z Y : Scheme.{u}} {ι : Type*}
    (i : Z ⟶ P) (j : Y ⟶ P) (a : Y ⟶ Z) (triangle : a ≫ i = j)
    (U : ι → P.Opens) (h : (⨆ m, i ⁻¹ᵁ U m) = ⊤) :
    (⨆ m, j ⁻¹ᵁ U m) = ⊤ := by
  have preim (m : ι) : j ⁻¹ᵁ U m = a ⁻¹ᵁ i ⁻¹ᵁ U m :=
    (congrArg (fun f : Y ⟶ P => f ⁻¹ᵁ U m) triangle).symm.trans
      (Scheme.Hom.comp_preimage a i (U m))
  exact (iSup_congr preim).trans (a.iSup_preimage_eq_top h)

private theorem cover_of_kernel {P Z Y : Scheme.{u}} {ι : Type*}
    (i : Z ⟶ P) [IsClosedImmersion i] (j : Y ⟶ P) (ker : i.ker ≤ j.ker)
    (U : ι → P.Opens) (h : (⨆ m, i ⁻¹ᵁ U m) = ⊤) : (⨆ m, j ⁻¹ᵁ U m) = ⊤ :=
  cover_of_factor i j (IsClosedImmersion.lift i j ker) (IsClosedImmersion.lift_fac i j ker) U h

/-- Every subscheme contained in the Lagrangian Grassmannian is covered by
the inverse images of the eight original Plücker pivot opens. -/
theorem linearSection_chart_cover {k : Type u} [Field k] {Y : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) (contained : lagrangianIdeal k ≤ j.ker) :
    (⨆ m : Fin 3 → Bool, subschemeChart j (chartIndex m)) = ⊤ :=
  cover_of_kernel (lagrangianIdeal k).subschemeι j
    ((Scheme.IdealSheafData.ker_subschemeι _).le.trans contained)
    (fun m : Fin 3 → Bool => Proj.basicOpen (polyGrading k 13) (X (chartIndex m)))
    (iSup_transversal_eq_top k)

end FanoThreefolds.PanelE.GenusNine.Transversal
