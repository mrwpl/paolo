import FanoThreefolds.NativeGenusSixConstructionSpecialProjectionCharts
import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneCharts

open AlgebraicGeometry CategoryTheory Opposite Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading X_mem_one)
open FanoThreefolds.PanelE.PointProjAtlas

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

private theorem appLE_of_affine_formula {X Y : Scheme.{u}} (π : X ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (inside : U ≤ π ⁻¹ᵁ V) (φ : Γ(Y,V) →+* Γ(X,U))
    (triangle : U.ι ≫ π = U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ hv.fromSpec) :
    π.appLE V U inside = CommRingCat.ofHom φ := by
  apply Spec.map_injective
  apply (cancel_mono hv.fromSpec).mp
  rw [IsAffineOpen.SpecMap_appLE_fromSpec π hv hu inside]
  calc
    hu.fromSpec ≫ π = hu.isoSpec.inv ≫ U.ι ≫ π := by rw [← Category.assoc, hu.isoSpec_inv_ι]
    _ = _ := by rw [triangle, hu.isoSpec_inv_toSpecΓ_assoc]

variable {k : Type u} [Field k]

private theorem pivot_eq_ratio {n : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (a b : Fin (n+1)) :
    let H := smallAmpleHyperplane j
    let U := subschemeChart j a
    let res := H.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    res (smallAmplePivotSection j b) = coordRatio j a b • res (smallAmplePivotSection j a) :=
  imageLinearForm_on_standardChart j a ⟨MvPolynomial.X b, X_mem_one k n b⟩

private theorem restrict_pullback_section {X Y : Scheme.{u}} (π : X ⟶ Y) (H : Y.Modules)
    (V : Y.Opens) (U : X.Opens) (inside : U ≤ π ⁻¹ᵁ V) (s : Γ(H,⊤)) :
    ((Scheme.Modules.pullback π).obj H).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (pullbackGlobalSections π H s) =
        pullbackSectionHom π H V U inside (H.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) := by
  rw [Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom π H (by simp)]
  exact (Stacks.AlgebraicGeometry.ProjChartCocycleMatch.resTop_pullbackSectionHom π H ⊤
    (by simp) (by simp) (le_top : U ≤ ⊤) s).trans
    (pullbackSectionHom_map π H ⊤ V le_top U inside (by simp) s).symm

variable [CharZero k] {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0)

/-- The actual section map of the global projection is its explicit quadratic-chart inclusion. -/
theorem specialProjection_appLE (a : Fin 7) :
    (specialProjection G F hc).appLE (dirChart G a) (sheetChart G F a)
      (specialProjection_preimage G F hc a).ge = CommRingCat.ofHom (baseChartMap G F hc a) :=
  appLE_of_affine_formula _ (isAffineOpen_subschemeChart (sheetIncl G F) a.succ)
    (isAffineOpen_subschemeChart (dirIncl G) a) _ _ (specialProjection_chart G F hc a)

/-- In the frame indexed by `a`, the pulled-back `b`th direction section has
the same ratio of homogeneous coordinates as on the supplied seven-plane. -/
theorem specialProjection_pulled_ratio (a b : Fin 7) :
    let π := specialProjection G F hc
    let H := smallAmpleHyperplane (dirIncl G)
    let U := sheetChart G F a
    let s := fun c : Fin 7 => pullbackGlobalSections π H (smallAmplePivotSection (dirIncl G) c)
    let res := ((Scheme.Modules.pullback π).obj H).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    res (s b) = coordRatio (sheetIncl G F) a.succ b.succ • res (s a) := by
  let π := specialProjection G F hc
  let H := smallAmpleHyperplane (dirIncl G)
  let U := sheetChart G F a
  let V := dirChart G a
  let h : U ≤ π ⁻¹ᵁ V := (specialProjection_preimage G F hc a).ge
  let t := smallAmplePivotSection (dirIncl G)
  let res := ((Scheme.Modules.pullback π).obj H).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  change res (pullbackGlobalSections π H (t b)) =
    coordRatio (sheetIncl G F) a.succ b.succ • res (pullbackGlobalSections π H (t a))
  have coef : π.appLE V U h (coordRatio (dirIncl G) a b) = coordRatio (sheetIncl G F) a.succ b.succ :=
    (ConcreteCategory.congr_hom (specialProjection_appLE G F hc a) _).trans (baseChartMap_ratio G F hc a b)
  rw [restrict_pullback_section π H V U h (t b), restrict_pullback_section π H V U h (t a)]
  rw [pivot_eq_ratio (dirIncl G) a b, pullbackSectionHom_smul, coef]

theorem specialProjection_sheet_ratio (a b : Fin 7) :
    let H := smallAmpleHyperplane (sheetIncl G F)
    let U := sheetChart G F a
    let res := H.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    res (smallAmplePivotSection (sheetIncl G F) b.succ) =
      coordRatio (sheetIncl G F) a.succ b.succ • res (smallAmplePivotSection (sheetIncl G F) a.succ) :=
  pivot_eq_ratio (sheetIncl G F) a.succ b.succ

end FanoThreefolds.PanelE.GenusSix.DirectionChart
