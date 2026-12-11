import FanoThreefolds.NativeGenusNineConstructionFrameFamilies
import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjectiveCoordinates

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SectionsToProjectiveSpace
open Stacks.ProjectiveSpaceChartRatio

universe u
namespace FanoThreefolds.PanelE.GenusNine

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

theorem coord_base_agrees (k : Type u) [Field k] (n : ℕ) :
    projToSpecCoeff k n = Stacks.LinearSystemScheme.projToSpec k n := by
  rw [projToSpecCoeff, Stacks.FiniteMorphismProjective.projZeroRingHom'_comp_algebraMap] <;> rfl

/-- For two families over the same field with a common normalized pivot,
equality of their maps even to the integral polynomial model determines all
their global functions, over arbitrary test schemes. -/
theorem normalized_sections_ext {k : Type u} [Field k] {T : Scheme.{u}} {n : ℕ}
    (s : T ⟶ Spec (.of k)) (v w : Fin (n + 1) → Γ(T, ⊤))
    (hv : Ideal.span (Set.range v) = ⊤) (hw : Ideal.span (Set.range w) = ⊤)
    (t : Fin (n + 1)) (vt : v t = 1) (wt : w t = 1)
    (he : toProjectiveSpaceAtUniverse v hv = toProjectiveSpaceAtUniverse w hw) : v = w := by
  have same : Stacks.LinearSystemScheme.coordMor s v hv = Stacks.LinearSystemScheme.coordMor s w hw := by
    apply hom_ext_polynomialModel
    · rw [coord_base_agrees]
      exact (Stacks.LinearSystemScheme.coordMor_comp_projToSpec s v hv).trans
        (Stacks.LinearSystemScheme.coordMor_comp_projToSpec s w hw).symm
    · exact (fromOfGlobalSections_comp_coordinateProjMap (baseRingHom s) v hv).trans
        (he.trans (fromOfGlobalSections_comp_coordinateProjMap (baseRingHom s) w hw).symm)
  have normalized := Stacks.LinearSystemScheme.eq_inv_mul_of_coordMor_eq s v w hv hw same t wt 1 vt.symm
  funext j
  have hj : w j = 1 * v j := congrFun normalized j
  exact (hj.trans (one_mul _)).symm

/-- Recover the normalized Grassmannian chart of a family in a given affine
open of the actual primitive subscheme, and identify every ordered minor. -/
theorem recover_quotient_chart_at {k : Type u} [Field k] {T : Scheme.{u}}
    (f : T ⟶ (lagrangianIdeal k).subscheme) (t : Fin 14) (v : Column)
    (slot : orderedSlot (v 0) (v 1) (v 2) = (false, t))
    (ht : (f ≫ (lagrangianIdeal k).subschemeι) ⁻¹ᵁ
      Proj.basicOpen (polyGrading k 13) (X t) = ⊤) :
    ∃ a : T ⟶ QuotientChart v,
      a ≫ Grassmannian.chart 3 6 v = f ≫ lagrangianToGrassmannian k ∧
      orderedValues (Stacks.LinearSystemScheme.chartCoords
          (f ≫ (lagrangianIdeal k).subschemeι) t ht) =
        Grassmannian.pluckerSections (k := 3) (n := 6) v a := by
  let p := f ≫ (lagrangianIdeal k).subschemeι
  let s := p ≫ projToSpecCoeff k 13
  let g := f ≫ lagrangianToGrassmannian k
  let q := Stacks.LinearSystemScheme.chartCoords p t ht
  have span : Ideal.span (Set.range q) = ⊤ := Stacks.LinearSystemScheme.span_range_chartCoords p t ht
  have norm : q t = 1 := Stacks.LinearSystemScheme.chartCoords_self p t ht
  have pivotValue : orderedValues q ((Grassmannian.pluckerIndexEquiv 3 6) v) = q t :=
    orderedValues_of_positive_slot q v slot
  have hp : p = Stacks.LinearSystemScheme.coordMor s q span :=
    Stacks.LinearSystemScheme.eq_coordMor_chartCoords s p (congrArg (p ≫ ·) (coord_base_agrees k 13).symm) t ht
  have square : g ≫ Grassmannian.pluckerMap 3 6 =
      toProjectiveSpaceAtUniverse (orderedValues q) ((span_orderedValues q).trans span) := calc
    _ = p ≫ toOrderedPlucker k := by simp only [g, p, Category.assoc, lagrangianToGrassmannian_plucker]
    _ = _ := (congrArg (· ≫ toOrderedPlucker k) hp).trans (polynomialSections_ordered (baseRingHom s) q span)
  have full : g ⁻¹ᵁ (Grassmannian.chart 3 6 v).opensRange = ⊤ := by
    rw [← Grassmannian.preimage_pluckerMap_basicOpen, ← Scheme.Hom.comp_preimage, square]
    change toProjectiveSpaceAtUniverse (orderedValues q) _ ⁻¹ᵁ
      Proj.basicOpen (coordGrading.{u} orderedDimension) (X ((Grassmannian.pluckerIndexEquiv 3 6) v)) = ⊤
    rw [preimage_basicOpen, pivotValue, norm, Scheme.basicOpen_one]
  have inside : Set.range g ⊆ Set.range (Grassmannian.chart 3 6 v) := by
    rintro _ ⟨x, rfl⟩
    exact (show x ∈ g ⁻¹ᵁ (Grassmannian.chart 3 6 v).opensRange from full.ge trivial)
  let a := IsOpenImmersion.lift (Grassmannian.chart 3 6 v) g inside
  have ha : a ≫ Grassmannian.chart 3 6 v = g := IsOpenImmersion.lift_fac _ _ _
  refine ⟨a, ha, normalized_sections_ext s _ _ ((span_orderedValues q).trans span)
    (Grassmannian.span_pluckerSections (k := 3) (n := 6) v a) ((Grassmannian.pluckerIndexEquiv 3 6) v)
    (pivotValue.trans norm) (Grassmannian.pluckerSections_self (k := 3) (n := 6) v a) ?_⟩
  rw [← square, ← ha, Category.assoc, Grassmannian.chart_comp_pluckerMap,
    Grassmannian.comp_chartPluckerMap]

end FanoThreefolds.PanelE.GenusNine
