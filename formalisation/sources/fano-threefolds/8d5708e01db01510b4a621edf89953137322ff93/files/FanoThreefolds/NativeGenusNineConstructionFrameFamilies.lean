import FanoThreefolds.NativeGenusNineConstructionOrderedMinors
import FanoThreefolds.NativeGenusNineConstructionModel
import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjectiveCoordinates

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff coordinateProjMap
  integralGradedHom mapDomain_integralGradedHom_eq_top)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.ProjectiveSpaceChartRatio
open Stacks.SectionsToProjectiveSpace

universe u
namespace FanoThreefolds.PanelE.GenusNine

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

noncomputable abbrev QuotientChart (v : Column) : Scheme.{u} :=
  Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} (k := 3) (n := 6) v) (ULift.{u} ℤ)))

noncomputable abbrev familyMatrix {T : Scheme.{u}} (v : Column) (a : T ⟶ QuotientChart v) :=
  Grassmannian.chartMatrix (k := 3) (n := 6) v (AffineSpace.toSpecMvPolyIntEquiv _ a)

theorem orderedValues_of_positive_slot {R : Type*} [Neg R] (q : Fin 14 → R) (v : Column)
    {j : Fin 14} (slot : orderedSlot (v 0) (v 1) (v 2) = (false,j)) :
    orderedValues q ((Grassmannian.pluckerIndexEquiv 3 6) v) = q j := by
  unfold orderedValues
  rw [Equiv.symm_apply_apply]
  change signedValue q (orderedSlot (v 0) (v 1) (v 2)) = signedValue q (false,j)
  exact congrArg (signedValue q) slot

private theorem primitive_coordinates {T : Scheme.{u}} (v : Column) (a : T ⟶ QuotientChart v)
    (h01 : symplecticRowPair (familyMatrix v a) 0 1 = 0)
    (h02 : symplecticRowPair (familyMatrix v a) 0 2 = 0)
    (h12 : symplecticRowPair (familyMatrix v a) 1 2 = 0) :
    ∃ q : Fin 14 → Γ(T,⊤), orderedValues q = Grassmannian.pluckerSections (k := 3) (n := 6) v a ∧
      Ideal.span (Set.range q) = ⊤ := by
  let M := familyMatrix v a
  have hp (i j : Fin 3) : M i (v j) = if i = j then 1 else 0 := by
    exact Grassmannian.chartMatrix_apply_self (k := 3) (n := 6)
      v (AffineSpace.toSpecMvPolyIntEquiv _ a) i j
  obtain ⟨q, hq⟩ := (normalized_primitive_iff_isotropic M v hp).2 ⟨h01, h02, h12⟩
  have ho : orderedValues q = Grassmannian.pluckerSections (k := 3) (n := 6) v a := by
    funext t
    exact ordered_minor M q hq ((Grassmannian.pluckerIndexEquiv 3 6).symm t)
  exact ⟨q, ho, (span_orderedValues q).symm.trans
    ((congrArg (fun r : Fin (Grassmannian.pluckerDim 3 6 + 1) → Γ(T,⊤) =>
      Ideal.span (Set.range r)) ho).trans (Grassmannian.span_pluckerSections (k := 3) (n := 6) v a))⟩

/-- An isotropic normalized quotient over any test scheme, including a
nonreduced one, induces a morphism into the scheme-theoretic primitive
subscheme over the given field. Both triangles are specified. -/
theorem factors_isotropic_family {k : Type u} [Field k] {T : Scheme.{u}}
    (s : T ⟶ Spec (.of k)) (v : Column) (a : T ⟶ QuotientChart v)
    (h01 : symplecticRowPair (familyMatrix v a) 0 1 = 0)
    (h02 : symplecticRowPair (familyMatrix v a) 0 2 = 0)
    (h12 : symplecticRowPair (familyMatrix v a) 1 2 = 0) :
    ∃ f : T ⟶ (lagrangianIdeal k).subscheme,
      f ≫ lagrangianToGrassmannian k = a ≫ Grassmannian.chart 3 6 v ∧
      f ≫ (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13 = s ∧
      ∀ j : Fin 14, orderedSlot (v 0) (v 1) (v 2) = (false, j) →
        (f ≫ (lagrangianIdeal k).subschemeι) ⁻¹ᵁ Proj.basicOpen (polyGrading k 13) (X j) = ⊤ := by
  obtain ⟨q, ho, span⟩ := primitive_coordinates v a h01 h02 h12
  let p := Proj.fromOfGlobalSections (polyGrading k 13) (eval₂Hom (baseRingHom s) q)
    (map_irrelevant_eval₂Hom_eq_top (baseRingHom s) q span)
  let g := a ≫ Grassmannian.chart 3 6 v
  have square : p ≫ toOrderedPlucker k = g ≫ Grassmannian.pluckerMap 3 6 := by
    change p ≫ toOrderedPlucker k = (a ≫ Grassmannian.chart 3 6 v) ≫ _
    rw [Category.assoc, Grassmannian.chart_comp_pluckerMap, Grassmannian.comp_chartPluckerMap]
    exact (polynomialSections_ordered (baseRingHom s) q span).trans
      (toProjectiveSpaceAtUniverse_congr ho _ _)
  let h := lagrangian_isPullback k
  refine ⟨h.lift p g square, h.lift_snd _ _ _, ?_, ?_⟩
  · rw [← Category.assoc, h.lift_fst]
    exact (fromOfGlobalSections_comp_projToSpecCoeff (baseRingHom s) q span).trans
      (toSpecΓ_SpecMap_baseRingHom s)
  · intro j slot
    have hn := (congrFun ho ((Grassmannian.pluckerIndexEquiv 3 6) v)).trans
      (Grassmannian.pluckerSections_self (k := 3) (n := 6) v a)
    have hj : q j = 1 := (orderedValues_of_positive_slot q v slot).symm.trans hn
    rw [h.lift_fst]
    change (Stacks.LinearSystemScheme.coordMor s q span) ⁻¹ᵁ
      Proj.basicOpen (polyGrading k 13) (X j) = ⊤
    rw [Stacks.LinearSystemScheme.coordMor_preimage_basicOpen, hj, Scheme.basicOpen_one]

/-- The two triangles determine the family on the primitive subscheme uniquely. -/
theorem primitive_family_ext {k : Type u} [Field k] {T : Scheme.{u}}
    {f g : T ⟶ (lagrangianIdeal k).subscheme}
    (hGr : f ≫ lagrangianToGrassmannian k = g ≫ lagrangianToGrassmannian k)
    (hbase : f ≫ (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13 =
      g ≫ (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13) : f = g := by
  apply (cancel_mono (lagrangianIdeal k).subschemeι).mp
  apply hom_ext_polynomialModel
  · simpa only [Category.assoc] using hbase
  · let l := (lagrangianIdeal k).subschemeι
    let p := primitiveEmbedding (ULift.{u} ℤ)
    let π := coordinateProjMap k 13 (integralGradedHom k 13) (mapDomain_integralGradedHom_eq_top k 13)
    let e := (polynomialComparison k 13).iso
    have triangle : toOrderedPlucker k = π ≫ p := calc
      _ = e.inv ≫ (e.hom ≫ π) ≫ p :=
        congrArg (fun t => e.inv ≫ t ≫ p) (polynomialComparison_iso_hom_comp_coordinateProjMap k 13).symm
      _ = e.inv ≫ e.hom ≫ π ≫ p := congrArg (fun t => e.inv ≫ t) (Category.assoc e.hom π p)
      _ = _ := e.inv_hom_id_assoc _
    have compat (a : T ⟶ (lagrangianIdeal k).subscheme) :
        ((a ≫ l) ≫ π) ≫ p = (a ≫ lagrangianToGrassmannian k) ≫ Grassmannian.pluckerMap 3 6 := calc
      _ = a ≫ l ≫ π ≫ p := (Category.assoc (a ≫ l) π p).trans (Category.assoc a l _)
      _ = a ≫ l ≫ toOrderedPlucker k := congrArg (fun t => a ≫ l ≫ t) triangle.symm
      _ = a ≫ lagrangianToGrassmannian k ≫ Grassmannian.pluckerMap 3 6 :=
        congrArg (fun t => a ≫ t) (lagrangianToGrassmannian_plucker k).symm
      _ = _ := (Category.assoc a (lagrangianToGrassmannian k) (Grassmannian.pluckerMap 3 6)).symm
    apply (cancel_mono p).mp
    exact (compat f).trans ((congrArg (fun t => t ≫ Grassmannian.pluckerMap 3 6) hGr).trans (compat g).symm)

end FanoThreefolds.PanelE.GenusNine
