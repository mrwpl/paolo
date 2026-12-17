import FanoThreefolds.NativeGenusTenConstructionAmbient
import FanoThreefolds.NativeGenusTenConstructionBoundaryPolynomials
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.DegreeOneZeroLocus

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

abbrev scalarForm : Lin k := ⟨X 0, X_mem_degree_one k 0⟩
abbrev scalarRow : Fin 1 → Lin k := fun _ => scalarForm k
abbrev boundary : (ambient k).IdealSheafData :=
  (PanelG.RegularCut.equationIdeal (scalarForm k)).comap (embedding k)
abbrev boundaryEmbedding := (boundary k).subschemeι ≫ embedding k
abbrev boundaryOpen (i : Fin 6) := subschemeChart (boundaryEmbedding k) (pivotIndex i)

theorem boundary_ker : (boundaryEmbedding k).ker = cut (scalarRow k) := by
  rw [boundaryEmbedding, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    boundary, Stacks.IdealSheaf.map_comap_of_isClosedImmersion, embedding,
    Scheme.IdealSheafData.ker_subschemeι]
  change PanelG.RegularCut.equationIdeal (scalarForm k) ⊔ adjointIdeal k =
    adjointIdeal k ⊔ ⨆ _ : Fin 1, PanelG.RegularCut.equationIdeal (scalarForm k)
  rw [iSup_const]
  exact sup_comm _ _

theorem mem_boundary (x : ambient k) :
    x ∈ (boundary k).support ↔ x ∉ subschemeChart (embedding k) 0 := by
  rw [boundary, Scheme.IdealSheafData.support_comap]
  exact Set.ext_iff.mp (ProjectiveSpectrum.Proj.support_zeroScheme_degreeSection_one
    (polyGrading k 13) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 14) k)
    (scalarForm k)) ((embedding k) x)

private abbrev renameVars :=
  MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 5).symm

private abbrev boundaryChartIdeal (i : Fin 6) :=
  Ideal.span (Set.range (evaluateRow i ∘ scalarRow k))

private theorem boundaryChartIdeal_eq (i : Fin 6) :
    boundaryChartIdeal k i =
      (Ideal.span {pivotPolynomial k i 0}).map (renameVars k).toRingHom := by
  have coord : evaluateRow i (scalarForm k) = renameVars k (pivotPolynomial k i 0) :=
    (evaluateRow_eq i (scalarForm k)).trans
      (congrArg (renameVars k) (congrFun (graphMap_coordinates k i) 0))
  have range : Set.range (evaluateRow i ∘ scalarRow k) = {evaluateRow i (scalarForm k)} :=
    Set.range_const (ι := Fin 1) (c := evaluateRow i (scalarForm k))
  rw [boundaryChartIdeal, range, coord, Ideal.map_span, Set.image_singleton] <;> rfl

/-- Surjection from the five original graph variables to actual boundary functions. -/
def boundaryMap (i : Fin 6) :
    MvPolynomial (Fin 5) k →+* Γ((boundary k).subscheme, boundaryOpen k i) :=
  (cutChart (scalarRow k) (boundaryEmbedding k) (boundary_ker k) i).toRingHom.comp
    ((Ideal.Quotient.mk (boundaryChartIdeal k i)).comp (renameVars k).toRingHom)

theorem boundaryMap_surjective (i : Fin 6) : Function.Surjective (boundaryMap k i) :=
  (cutChart (scalarRow k) (boundaryEmbedding k) (boundary_ker k) i).surjective.comp
    (Ideal.Quotient.mk_surjective.comp (renameVars k).surjective)

theorem boundaryMap_kernel (i : Fin 6) :
    RingHom.ker (boundaryMap k i) = Ideal.span {pivotPolynomial k i 0} := by
  let e := cutChart (scalarRow k) (boundaryEmbedding k) (boundary_ker k) i
  have ker : RingHom.ker (boundaryMap k i) =
      (boundaryChartIdeal k i).comap (renameVars k).toRingHom := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_comap]
    change e (Ideal.Quotient.mk (boundaryChartIdeal k i) (renameVars k p)) = 0 ↔
      renameVars k p ∈ boundaryChartIdeal k i
    rw [e.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  rw [ker, boundaryChartIdeal_eq]
  exact Ideal.comap_map_of_bijective (renameVars k).toRingHom (renameVars k).bijective
    (I := Ideal.span {pivotPolynomial k i 0})

theorem boundaryMap_pivot (i j : Fin 6) :
    boundaryMap k i (pivotPolynomial k i j) =
      coordRatio (boundaryEmbedding k) (pivotIndex i) (pivotIndex j) := by
  have coord : pivotPolynomial k i j =
      graphMap k i (dehomCoeff k (pivotIndex i) (X (pivotIndex j))) :=
    (congrFun (graphMap_coordinates k i) (pivotIndex j)).symm
  rw [coord]
  exact cutChart_coordinate (scalarRow k) (boundaryEmbedding k) (boundary_ker k) i (pivotIndex j)

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
