import FanoThreefolds.NativeGenusNineConstructionSlicePivot
import FanoThreefolds.NativeGenusNineConstructionTestForms
import FanoThreefolds.NativeGenusNineConstructionCellPolynomials
import FanoThreefolds.NativeGenusNineConstructionCutCharts
import FanoThreefolds.NativeGenusNineConstructionSectionCover
import FanoThreefolds.PanelEPointProjAtlasTransitions

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio overlap_eq_basicOpen)
universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice
open Transversal
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]
theorem row_value {R : Type u} [CommRing R] (φ : MvPolynomial (Fin 14) k →+* R) (i : Fin 6) :
    φ (rowForms k i).val = sections (fun j => φ (X j)) i := by
  fin_cases i <;> first | exact map_add _ _ _ | exact map_sub _ _ _

theorem cutEquiv_generators {Z : Scheme.{u}} (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [IsClosedImmersion j] (h : j.ker = sliceIdeal k) (t : Fin 14) (p : MvPolynomial (Fin 13) k) :
    linearCutChartEquiv (rowForms k) (lagrangianIdeal k) t j h
      (Ideal.Quotient.mk _ (chartPresentation (lagrangianIdeal k).subschemeι t p)) = chartPresentation j t p := by
  unfold linearCutChartEquiv
  apply FanoThreefolds.PanelE.API20261208.GenusEight.Frame.samePresentation_apply

/-- The six hyperplanes vanish as elements of every actual chart ring. -/
theorem zero_rows (t : Fin 14) (i : Fin 6) :
    sections (coordRatio (inclusion k) t) i = 0 := by
  let j := inclusion k
  let φ := (chartPresentation j t).comp (dehomCoeff k t)
  have gen : dehomCoeff k t (rowForms k i).val ∈ ambientLinearIdeal (rowForms k) t :=
    Ideal.subset_span ⟨i,rfl⟩
  have inKer : dehomCoeff k t (rowForms k i).val ∈ RingHom.ker (chartPresentation j t) := by
    rw [linearCut_kernel (rowForms k) (lagrangianIdeal k) t j (Scheme.IdealSheafData.ker_subschemeι _)]
    exact (show ambientLinearIdeal (rowForms k) t ≤
      RingHom.ker (chartPresentation (lagrangianIdeal k).subschemeι t) ⊔
        ambientLinearIdeal (rowForms k) t from le_sup_right) gen
  exact (row_value k φ i).symm.trans (RingHom.mem_ker.mp inKer)

private theorem slice_chart_cover :
    (⨆ m : Fin 3 → Bool, subschemeChart (inclusion k) (chartIndex m)) = ⊤ := by
  apply linearSection_chart_cover
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact le_sup_left

private theorem slice_graph (m : Fin 3 → Bool) :
    ∃ v : Fin 6 → Γ(sliceScheme k, subschemeChart (inclusion k) (chartIndex m)),
      coordRatio (inclusion k) (chartIndex m) = graphValues m v := by
  let j := inclusion k
  let G := lagrangianIdeal k
  let t := chartIndex m
  let P := chartPresentation G.subschemeι t
  let e := linearCutChartEquiv (rowForms k) G t j (Scheme.IdealSheafData.ker_subschemeι _)
  let toCut := e.toRingHom.comp (Ideal.Quotient.mk _)
  let φ := toCut.comp (cellRing k m).symm.toRingHom
  refine ⟨φ ∘ MvPolynomial.X, ?_⟩
  refine Eq.trans ?_ (graphValues_map m φ (MvPolynomial.X (R := k)))
  funext i
  let xi := dehomCoeff k t (X i)
  let gi := graphValues m (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) k) i
  have back : (cellRing k m).symm gi = P xi :=
    (cellRing k m).symm_apply_eq.mpr (substitution_dehom_X k m i).symm
  exact (cutEquiv_generators k j (Scheme.IdealSheafData.ker_subschemeι _) t xi).symm.trans
    (congrArg toCut back.symm)

private theorem big_coordinate_unit [CharZero k] (m : Fin 3 → Bool) :
    IsUnit (coordRatio (inclusion k) (chartIndex m) 0) := by
  let j := inclusion k
  let t := chartIndex m
  let q := coordRatio j t
  obtain ⟨v, vals⟩ := slice_graph k m
  have pivot : q t = 1 := by
    change chartPresentation j t (dehomCoeff k t (X t)) = _
    rw [dehomCoeff_X_self,map_one]
  have exp := (congrArg Primitive.expand vals).trans (graphValues_expand m v)
  let κ := (chartPresentation j t).comp (C : k →+* MvPolynomial (Fin 13) k)
  exact pivot_unit κ (graph m v) q exp (zero_rows k t) t pivot

theorem test_open_top [CharZero k] : subschemeChart (inclusion k) (0 : Fin 14) = ⊤ := by
  apply top_unique
  rw [← slice_chart_cover k]
  apply iSup_le
  intro m
  have unit := big_coordinate_unit k m
  exact inf_eq_left.mp ((overlap_eq_basicOpen (inclusion k) (chartIndex m) 0).trans
    (Scheme.basicOpen_of_isUnit (sliceScheme k) unit))

end FanoThreefolds.PanelE.GenusNine.TestSlice
