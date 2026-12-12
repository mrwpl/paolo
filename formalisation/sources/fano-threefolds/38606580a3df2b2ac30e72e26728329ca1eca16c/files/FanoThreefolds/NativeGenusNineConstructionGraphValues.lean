import FanoThreefolds.NativeGenusNineConstructionChartIso
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.LinearSystemScheme (chartCoords)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

variable {R : Type u} [CommRing R]

def graphValues (m : Fin 3 → Bool) (v : Fin 6 → R) : Fin 14 → R :=
  Primitive.restrict (increasingMinors (graph m v))

theorem graphValues_expand (m : Fin 3 → Bool) (v : Fin 6 → R) :
    Primitive.expand (graphValues m v) = increasingMinors (graph m v) := by
  obtain ⟨q, eqn⟩ := (normalized_primitive_iff_isotropic (graph m v) (pivot m) (graph_chosen m v)).2
    ⟨graph_isotropic m v 0 1, graph_isotropic m v 0 2, graph_isotropic m v 1 2⟩
  unfold graphValues
  rw [← eqn, Primitive.restrict_expand]

/-- The fourteen dehomogenized Plücker sections of a graph are its actual
signed minors, including for nonreduced test schemes. -/
theorem chartCoords_graph {k : Type u} [Field k] {T : Scheme.{u}}
    (m : Fin 3 → Bool) (a : T ⟶ (lagrangianIdeal k).subscheme) (v : Fin 6 → Γ(T, ⊤))
    (inChart : (a ≫ (lagrangianIdeal k).subschemeι) ⁻¹ᵁ
      Proj.basicOpen (polyGrading k 13) (X (chartIndex m)) = ⊤)
    (family : graphChart m v ≫ Grassmannian.chart 3 6 (pivot m) = a ≫ lagrangianToGrassmannian k) :
    chartCoords (a ≫ (lagrangianIdeal k).subschemeι) (chartIndex m) inChart = graphValues m v := by
  obtain ⟨g, hg, sections⟩ := recover_quotient_chart_at a (chartIndex m) (pivot m) (positive_pivot m) inChart
  have h : g = graphChart m v := (cancel_mono (Grassmannian.chart 3 6 (pivot m))).mp (hg.trans family.symm)
  subst g
  let p := chartCoords (a ≫ (lagrangianIdeal k).subschemeι) (chartIndex m) inChart
  have eqn : Primitive.expand p = increasingMinors (graph m v) := by
    rw [← graphChart_matrix m v]
    exact expand_of_ordered_family (pivot m) (graphChart m v) p sections
  exact (Primitive.restrict_expand p).symm.trans (congrArg Primitive.restrict eqn)

variable (k : Type u) [Field k] (m : Fin 3 → Bool)
noncomputable def graphIso := Classical.choose (exists_affine_chart_iso k m)
noncomputable def specCellIso :
    Spec (.of (MvPolynomial (ULift.{u} (Fin 6)) k)) ≅ (openChart k m).toScheme :=
  (AffineSpace.SpecIso (ULift.{u} (Fin 6)) (.of k)).symm ≪≫ graphIso k m

@[reassoc] theorem specCellIso_over :
    (specCellIso k m).hom ≫ (openChart k m).ι ≫ (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13 =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin 6)) k)) := by
  rw [specCellIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, graphIso,
    (Classical.choose_spec (exists_affine_chart_iso k m)).1, AffineSpace.SpecIso_inv_over]

noncomputable def specVars : Fin 6 → Γ(Spec (.of (MvPolynomial (ULift.{u} (Fin 6)) k)), ⊤) :=
  fun j => (Scheme.ΓSpecIso (.of _)).inv (MvPolynomial.X (ULift.up j))

theorem specCellIso_family :
    graphChart m (specVars k) ≫ Grassmannian.chart 3 6 (pivot m) =
      ((specCellIso k m).hom ≫ (openChart k m).ι) ≫ lagrangianToGrassmannian k := by
  let S := Spec (.of k)
  let e := AffineSpace.SpecIso (ULift.{u} (Fin 6)) (CommRingCat.of k)
  let w : Fin 6 → Γ(AffineSpace (ULift.{u} (Fin 6)) S, ⊤) := fun j => AffineSpace.coord S (ULift.up j)
  have vals : e.inv.appTop ∘ w = specVars k :=
    funext fun j => AffineSpace.SpecIso_inv_appTop_coord _ (ULift.up j)
  rw [Category.assoc, specCellIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, graphIso,
    (Classical.choose_spec (exists_affine_chart_iso k m)).2, ← Category.assoc, graphChart_comp]
  rw [← vals]

noncomputable def cellRing : Γ((lagrangianIdeal k).subscheme, openChart k m) ≃+*
    MvPolynomial (Fin 6) k :=
  (openChart k m).topIso.symm.commRingCatIsoToRingEquiv.trans
    (((Scheme.Γ.mapIso (specCellIso k m).op).commRingCatIsoToRingEquiv.trans
      (Scheme.ΓSpecIso (.of _)).commRingCatIsoToRingEquiv).trans
        (renameEquiv k Equiv.ulift).toRingEquiv)

end FanoThreefolds.PanelE.GenusNine.Transversal
