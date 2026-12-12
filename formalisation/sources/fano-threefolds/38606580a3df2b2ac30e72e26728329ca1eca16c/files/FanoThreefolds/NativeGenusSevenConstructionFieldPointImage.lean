import FanoThreefolds.NativeGenusSevenConstructionFieldChartParity
import FanoThreefolds.NativeGenusSevenConstructionIsotropicLift
import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Plucker

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
noncomputable section

/-- A field-valued native chart point lies in the half-spin image exactly when
its row space is totally isotropic and meets the fixed second coordinate plane
in even dimension. The lift preserves the supplied map to the original base. -/
theorem fieldPoint_spinor_iff {k K : Type u} [Field k] [Field K] [CharZero K]
    (s : Spec (.of K) ⟶ Spec (.of k)) (c : Fin 5 ↪ Fin 10) (y : Spec (.of K) ⟶ columnChart c) :
    (∃ g : Spec (.of K) ⟶ (spinorIdeal k).subscheme, g ≫ spinorToGrassmannian k = chartPointOver s c y) ↔
      TotallyIsotropic (fieldChartMatrix K c y) ∧
        Even (Module.finrank K ↥(rowIntersectionWithSecondPlane (fieldChartMatrix K c y))) := by
  refine Iff.trans ?_ (fieldChart_even_test K c y).symm
  let T := Spec (.of K)
  let M : Matrix (Fin 5) (Fin 10) Γ(T,⊤) :=
    Grassmannian.chartMatrix (k := 5) (n := 10) c (AffineSpace.toSpecMvPolyIntEquiv _ y)
  constructor
  · rintro ⟨g,hg⟩
    let i := (spinorIdeal k).subschemeι
    let x := IsLocalRing.closedPoint K
    have inCharts : g x ∈ (⨆ j, subschemeChart i j) :=
      (iSup_subschemeChart_eq_top i).symm ▸
        (show g x ∈ (⊤ : (spinorIdeal k).subscheme.Opens) from trivial)
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp inCharts
    have inside : ⊤ ≤ g ⁻¹ᵁ subschemeChart i j := fun z _ => (Subsingleton.elim z x).symm ▸ hj
    let m := evenMask j
    let a := (g.appLE _ ⊤ inside).hom ∘ parameters j (schemeCoordinates k j)
    let z := graphChart m a
    let s' := g ≫ i ≫ projToSpecCoeff k 15
    have agree : chartPointOver s c y = chartPointOver s' (pivot m) z :=
      hg.symm.trans (spinorToGrassmannian_on_chart g j inside)
    have same : y ≫ Grassmannian.chart 5 10 c = z ≫ Grassmannian.chart 5 10 (pivot m) :=
      (chartPointOver_toIntegral s c y).symm.trans
        ((congrArg (fun h : T ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k)) =>
          h ≫ Grassmannian.schemeOver.toIntegral 5 10 (Spec (.of k))) agree).trans
            (chartPointOver_toIntegral s' (pivot m) z))
    obtain ⟨D,unitD,mat⟩ := Grassmannian.exists_isUnit_det_chartMatrix_eq_mul
      (k := 5) (n := 10) (ι := c) (κ := pivot m) y z same
    change M = D * familyMatrix m z at mat
    have iz : TotallyIsotropic (familyMatrix m z) := by
      change TotallyIsotropic (familyMatrix m (graphChart m a))
      rw [graphChart_matrix]
      exact graph_isotropic m a
    have im : TotallyIsotropic M := by
      rw [mat]
      exact isotropic_left D _ iz
    refine ⟨im,j,?_⟩
    change IsUnit (Grassmannian.plucker M (pivot m))
    have zself : Grassmannian.plucker (familyMatrix m z) (pivot m) = 1 :=
      Grassmannian.plucker_chartMatrix_self (k := 5) (n := 10) (pivot m)
        (AffineSpace.toSpecMvPolyIntEquiv _ z)
    rw [mat,Grassmannian.plucker_mul D (familyMatrix m z) (pivot m),zself,mul_one]
    exact unitD
  · rintro ⟨im,j,hj⟩
    let m := evenMask j
    obtain ⟨z,same⟩ := Grassmannian.exists_comp_chart_eq_of_isUnit_det
      (k := 5) (n := 10) (ι := pivot m) (κ := c) y hj
    obtain ⟨D,_,mat⟩ := Grassmannian.exists_isUnit_det_chartMatrix_eq_mul
      (k := 5) (n := 10) (ι := pivot m) (κ := c) z y same
    change familyMatrix m z = D * M at mat
    have iz : TotallyIsotropic (familyMatrix m z) := by
      rw [mat]
      exact isotropic_left D M im
    obtain ⟨g,hg,_,_⟩ := lift_even_isotropic s j z iz
    have overBase : chartPointOver s (pivot m) z = chartPointOver s c y := by
      apply pullback.hom_ext
      · exact (chartPointOver_base s (pivot m) z).trans (chartPointOver_base s c y).symm
      · exact (chartPointOver_toIntegral s (pivot m) z).trans
          (same.trans (chartPointOver_toIntegral s c y).symm)
    exact ⟨g,hg.trans overBase⟩

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
