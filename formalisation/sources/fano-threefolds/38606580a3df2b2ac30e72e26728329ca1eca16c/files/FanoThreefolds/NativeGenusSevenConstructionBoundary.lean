import FanoThreefolds.NativeGenusSevenConstructionAmbientModel
import FanoThreefolds.NativeGenusSevenConstructionAffineGenericPoint
import FanoThreefolds.NativeGenusSevenConstructionSmoothFlag
import FanoThreefolds.NativeGenusSevenConstructionBoundaryPolynomials
import FanoThreefolds.PanelBRestartConstructionBoundaryCharts
import FanoThreefolds.PanelEPointProjAtlas
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.DegreeOneZeroLocus

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio overlap_eq_basicOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

abbrev scalarForm : Flag.Lin k := ⟨X 0, X_mem_degree_one k 0⟩
abbrev scalarRow : Fin 1 → Flag.Lin k := fun _ => scalarForm k
abbrev boundary : (ambient k).IdealSheafData :=
  (PanelG.RegularCut.equationIdeal (scalarForm k)).comap (embedding k)
abbrev boundaryEmbedding := (boundary k).subschemeι ≫ embedding k

theorem boundary_ker : (boundaryEmbedding k).ker = Flag.cut (scalarRow k) := by
  rw [boundaryEmbedding, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    boundary, Stacks.IdealSheaf.map_comap_of_isClosedImmersion,embedding,
    Scheme.IdealSheafData.ker_subschemeι]
  change PanelG.RegularCut.equationIdeal (scalarForm k) ⊔ spinorIdeal k =
    spinorIdeal k ⊔ ⨆ _ : Fin 1, PanelG.RegularCut.equationIdeal (scalarForm k)
  rw [iSup_const]
  exact sup_comm _ _

theorem mem_boundary (x : ambient k) :
    x ∈ (boundary k).support ↔ x ∉ subschemeChart (embedding k) 0 := by
  rw [boundary,Scheme.IdealSheafData.support_comap]
  exact Set.ext_iff.mp (ProjectiveSpectrum.Proj.support_zeroScheme_degreeSection_one
    (polyGrading k 15) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 16) k)
    (scalarForm k)) ((embedding k) x)

theorem boundary_chart_domain (j : Fin 16) (nonzero : j ≠ 0) :
    IsDomain Γ((boundary k).subscheme,subschemeChart (boundaryEmbedding k) j) := by
  let E := MvPolynomial.renameEquiv k (Equiv.ulift : Flag.Vars.{u} ≃ Fin 10).symm
  let b := chartVector j (X (R := k)) 0
  have coord : Flag.evaluateRow j (scalarForm k) = E b :=
    (Flag.evaluateRow_eq j (scalarForm k)).trans (congrArg E (congrFun (graphMap_coordinates k j) 0))
  have pri : Prime (Flag.evaluateRow j (scalarForm k)) := coord ▸
    (MulEquiv.prime_iff E).mpr (prime_scalar_polynomial j nonzero)
  have range : Set.range ((Flag.evaluateRow j) ∘ scalarRow k) = {Flag.evaluateRow j (scalarForm k)} := by
    change Set.range (fun _ : Fin 1 => Flag.evaluateRow j (scalarForm k)) =
      {Flag.evaluateRow j (scalarForm k)}
    exact Set.range_const (ι := Fin 1) (c := Flag.evaluateRow j (scalarForm k))
  letI : (Ideal.span (Set.range ((Flag.evaluateRow j) ∘ scalarRow k))).IsPrime := by
    rw [range]
    exact Ideal.isPrime_span_singleton_of_prime pri
  letI : IsDomain (Flag.relativeRing (scalarRow k) j) := Ideal.Quotient.isDomain _
  exact (Flag.cutChart (scalarRow k) (boundaryEmbedding k) (boundary_ker k) j).symm.toMulEquiv.isDomain _

/-- A scalar-zero Cartan solution whose other fifteen coordinates are all nonzero.
The alternating matrix has entries j−i, and the four-form is its displayed kernel vector. -/
def boundaryVector : Fin 16 → k := ![0,1,2,3,4,1,2,3,1,2,1,1,-4,6,-4,1]

theorem boundaryVector_valid : cartanValue (boundaryVector k) = 0 := by
  funext i
  fin_cases i <;> norm_num [cartanValue,boundaryVector]

private theorem boundarySample {j : Fin 16} (h : j ≠ 0) [CharZero k] :
    coordRatio (boundaryEmbedding k) 1 j ≠ 0 := by
  let b := boundaryVector k
  let ψ := evaluateChart (RingHom.id k) 1 b
  have transform : ψ.comp (dehomCoeff k (1 : Fin 16)) = eval₂Hom (RingHom.id k) b :=
    evaluateChart_dehom _ _ b (by rfl)
  have π (i : Fin 16) : ψ (dehomCoeff k 1 (X i)) = b i :=
    (DFunLike.congr_fun transform (X i)).trans (eval₂Hom_X' _ _ i)
  have nz : b j ≠ 0 := by fin_cases j <;> first | exact (h rfl).elim | norm_num [b,boundaryVector]
  have kill : RingHom.ker (chartPresentation (boundaryEmbedding k) 1) ≤ RingHom.ker ψ := by
    rw [Flag.cut_kernel (scalarRow k) (boundaryEmbedding k) (boundary_ker k) 1,
      Flag.graphAlgebra_kernel,show RingHom.ker (chartPresentation (spinorIdeal k).subschemeι 1) = _
        from formsChartKernel (fun _ : Fin 10 => 2) (cartanQuadrics k) 1]
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨r,rfl⟩
      apply RingHom.mem_ker.mpr
      exact (DFunLike.congr_fun transform _).trans ((eval_cartanQuadrics _ b r).trans
        (congrFun (boundaryVector_valid k) r))
    · apply Ideal.span_le.mpr
      rintro _ ⟨r,rfl⟩
      apply RingHom.mem_ker.mpr
      rw [Function.comp_apply, Flag.dehomLin_eq]
      exact π 0
  intro hz
  exact nz ((π j).symm.trans (RingHom.mem_ker.mp (kill (RingHom.mem_ker.mpr hz))))

private abbrev boundaryChart (t : {i : Fin 16 // i ≠ 0}) : (boundary k).subscheme.Opens :=
  subschemeChart (boundaryEmbedding k) t.val

private theorem boundary_charts_cover : TopologicalSpace.IsOpenCover (boundaryChart k) := by
  let j := boundaryEmbedding k
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨t,ht⟩ := (TopologicalSpace.IsOpenCover.mk (iSup_subschemeChart_eq_top j)).exists_mem x
  have sup : (boundary k).subschemeι x ∈ (boundary k).support :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (boundary k)) _).mp ⟨x,rfl⟩
  have diff : t ≠ 0 := by rintro rfl; exact (mem_boundary k _).mp sup ht
  exact (le_iSup (boundaryChart k) ⟨t,diff⟩) ht

private theorem boundary_open_integral (t : {i : Fin 16 // i ≠ 0}) :
    IsIntegral (boundaryChart k t).toScheme := by
  letI : IsDomain Γ((boundary k).subscheme, boundaryChart k t) := boundary_chart_domain k t.val t.property
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (boundaryEmbedding k) t.val).isoSpec.inv

private theorem boundary_common_point [CharZero k] :
    ∃ x : (boundary k).subscheme, ∀ t, x ∈ boundaryChart k t := by
  let j := boundaryEmbedding k
  let U := subschemeChart j (1 : Fin 16)
  have aff : IsAffineOpen U := isAffineOpen_subschemeChart j (1 : Fin 16)
  have dom : IsDomain Γ((boundary k).subscheme, U) := boundary_chart_domain k 1 (by decide)
  obtain ⟨x, hx⟩ := affine_point_of_nonzero_sections (X := (boundary k).subscheme) (U := U) aff dom
  apply common_point_of_basicOpen_overlaps U (boundaryChart k)
    (fun t => coordRatio j 1 t.val) (fun t => overlap_eq_basicOpen j 1 t.val)
  exact ⟨x, fun t => hx (coordRatio j 1 t.val) (boundarySample k t.property)⟩

theorem boundary_integral [CharZero k] : IsIntegral (boundary k).subscheme := by
  obtain ⟨x, hx⟩ := boundary_common_point k
  exact PanelB.Plucker.integral_of_common_charts (boundaryChart k) (boundary_charts_cover k)
    (boundary_open_integral k) x hx

end
end FanoThreefolds.PanelE.GenusSeven.Spinor
