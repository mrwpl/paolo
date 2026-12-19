import FanoThreefolds.PanelECenteredImageCoordinates
import FanoThreefolds.PanelEProjectedBertini
import FanoThreefolds.PanelEProjectedCutRatioField
import FanoThreefolds.PanelEProjectedSystems
import FanoThreefolds.PanelEProjectionChart
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import FanoThreefolds.PanelEFiniteDirectionDimension

section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveChart
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges (linearForm coe_linearForm twistOne formSection mem_nonvanishingOpen_formSection_iff)

universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The translated linear equation in the homogeneous polynomial ring. -/
noncomputable def centeredHyperplane {k : Type u} [Field k] {m : ℕ}
    (j : Fin (m+1)) (c : Fin m → k) (a : Fin m) : polyGrading k m 1 :=
  ⟨MvPolynomial.X (j.succAbove a),X_mem_one k m _⟩ -
    c a • (⟨MvPolynomial.X j,X_mem_one k m j⟩ : polyGrading k m 1)

@[simp] theorem centeredHyperplane_val {k : Type u} [Field k] {m : ℕ}
    (j : Fin (m+1)) (c : Fin m → k) (a : Fin m) :
    (centeredHyperplane j c a).val = X (j.succAbove a) - C (c a) * X j :=
  congrArg (fun t => X (j.succAbove a) - t) (MvPolynomial.smul_eq_C_mul (X j) (c a))

/-- Sections on the original scheme pulled back from the specified hyperplanes. -/
noncomputable abbrev centeredHyperplaneSections {k : Type u} [Field k] {m : ℕ} {X : Scheme.{u}}
    (f : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1)) (c : Fin m → k)
    (a : Fin m) : Γ((Scheme.Modules.pullback f).obj (twistOne k m),⊤) :=
  pullbackGlobalSections f (twistOne k m) (formSection (centeredHyperplane j c a))

/-- Dehomogenizing the specified equation gives the translated coordinate on
the whole actual image chart. -/
theorem centeredHyperplane_chartPresentation {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1)) (c : Fin m → k) (a : Fin m) :
    chartPresentation i j (dehomCoeff k j (centeredHyperplane j c a).val) =
      centeredImageCoords i j c a := by
  let D := dehomCoeff k j
  have const (r : k) : D (MvPolynomial.C r) = MvPolynomial.C r := by
    change dehomCoeff k j _ = _
    rw [dehomCoeff_eq_aeval,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  have deh : D (centeredHyperplane j c a).val = MvPolynomial.X a - C (c a) := by
    rw [centeredHyperplane_val,D.map_sub,D.map_mul,const,dehomCoeff_X_succAbove,
      dehomCoeff_X_self,mul_one]
  let q := i ≫ projToSpecCoeff k m
  let U := subschemeChart i j
  have base : q.appTop ≫ Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op = q.appLE ⊤ U le_top := by
    rw [←appLE_top_top_eq_appTop q (by simp)]
    exact q.appLE_map _ _
  change chartPresentation i j (D _) = chartPresentation i j _ - _
  rw [deh,(chartPresentation i j).map_sub,chartPresentation_C]
  exact congrArg (fun x : Γ(Y,U) => chartPresentation i j (MvPolynomial.X a) - x)
    (ConcreteCategory.congr_hom base ((Scheme.ΓSpecIso (.of k)).inv (c a))).symm

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem map_centered_coefficients {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι]
    (φ : A →+* B) (u v : ι → A) :
    φ (∑ i : ι, u i * v i) = ∑ i : ι, φ (u i) * φ (v i) :=
  (map_sum φ (fun i : ι => u i * v i) Finset.univ).trans
    (Finset.sum_congr rfl (fun i _ => φ.map_mul (u i) (v i)))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem centeredHyperplane_decomposition {k : Type u} [Field k] {m : ℕ}
    (j : Fin (m+1)) (c : Fin m → k) (v : Fin (m+1) → k) :
    (linearForm v).val =
      (∑ a : Fin m, C (v (j.succAbove a)) * (centeredHyperplane j c a).val) +
        C (v j + ∑ a : Fin m, v (j.succAbove a) * c a) * X j := by
  classical
  let φ : k →+* MvPolynomial (Fin (m+1)) k := MvPolynomial.C
  have sumC : φ (∑ a : Fin m, v (j.succAbove a) * c a) =
      ∑ a : Fin m, φ (v (j.succAbove a)) * φ (c a) :=
    map_centered_coefficients φ (fun a : Fin m => v (j.succAbove a)) c
  rw [coe_linearForm,Fin.sum_univ_succAbove _ j]
  simp only [centeredHyperplane_val,MvPolynomial.smul_eq_C_mul,mul_sub,Finset.sum_sub_distrib,
    C.map_add,add_mul]
  rw [show MvPolynomial.C (∑ a : Fin m, v (j.succAbove a) * c a) =
      ∑ a : Fin m, MvPolynomial.C (v (j.succAbove a)) * MvPolynomial.C (c a) from sumC]
  simp only [Finset.sum_mul,mul_assoc]
  abel

/-- The common zero set of the *specified* centered forms is the closed
point they pass through, at every point of the projective scheme. -/
theorem centeredHyperplanes_cut_point {k : Type u} [Field k] [IsAlgClosed k] {m : ℕ}
    (j : Fin (m+1)) (c : Fin m → k) (y : AlgebraicGeometry.Proj (polyGrading k m))
    (closed : IsClosed ({y} : Set _)) (pivot : (MvPolynomial.X j : MvPolynomial _ k) ∉ y.asHomogeneousIdeal)
    (through : ∀ a, (centeredHyperplane j c a).val ∈ y.asHomogeneousIdeal)
    (z : AlgebraicGeometry.Proj (polyGrading k m)) :
    (∀ a, (centeredHyperplane j c a).val ∈ z.asHomogeneousIdeal) ↔ z = y := by
  classical
  obtain ⟨h,_,actual⟩ := exists_projected_point_coordinates y closed
  refine ⟨fun hz => (actual z).mp (fun l => ?_),?_⟩
  swap
  · rintro rfl
    exact through
  let v := h l
  let d := v j + ∑ a : Fin m, v (j.succAbove a) * c a
  let b := ∑ a : Fin m, C (v (j.succAbove a)) * (centeredHyperplane j c a).val
  have decomp : (linearForm v).val = b + C d * MvPolynomial.X j :=
    centeredHyperplane_decomposition j c v
  have sumMem {I : Ideal (MvPolynomial (Fin (m+1)) k)}
      (centers : ∀ a, (centeredHyperplane j c a).val ∈ I) : b ∈ I :=
    I.sum_mem fun a _ => I.mul_mem_left _ (centers a)
  have hlin : (linearForm v).val ∈ y.asHomogeneousIdeal := (actual y).mpr rfl l
  have prod : C d * MvPolynomial.X j ∈ y.asHomogeneousIdeal.toIdeal := by
    rw [decomp] at hlin
    exact (y.asHomogeneousIdeal.toIdeal.add_mem_iff_right (sumMem through)).mp hlin
  have hd : d = 0 := by
    by_contra nz
    exact pivot ((y.asHomogeneousIdeal.toIdeal.unit_mul_mem_iff_mem
      ((isUnit_iff_ne_zero.mpr nz).map C)).mp prod)
  change (linearForm v).val ∈ z.asHomogeneousIdeal.toIdeal
  rw [decomp,hd,map_zero,zero_mul,add_zero]
  exact sumMem hz

set_option maxHeartbeats 650000 in
/-- The original homogeneous sections pull back to zero on the *scheme*
point whose ratios were used to center the forms. -/
theorem centeredHyperplane_vanish_atPoint {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (p : Spec (.of k) ⟶ Y)
    (overk : p ≫ i ≫ projToSpecCoeff k m = 𝟙 _) (j : Fin (m+1))
    (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart i j) (a : Fin m) :
    centeredHyperplaneSections (p ≫ i) j (imageCoordinateValues i j p inside) a = 0 := by
  let U := subschemeChart i j
  let c := imageCoordinateValues i j p inside
  let F := centeredHyperplane j c a
  let L := twistOne k m
  let M := (Scheme.Modules.pullback i).obj L
  let v := formSection F
  let res := M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  let fr := formSection (⟨MvPolynomial.X j,X_mem_one k m j⟩ : polyGrading k m 1)
  let w := res (pullbackGlobalSections i L fr)
  have onU : res (pullbackGlobalSections i L v) = centeredImageCoords i j c a • w :=
    (imageLinearForm_on_standardChart i j F).trans
      (congrArg (fun b : Γ(Y,U) => b • w) (centeredHyperplane_chartPresentation i j c a))
  have value0 : p.appLE U ⊤ inside (centeredImageCoords i j c a) = 0 :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.injective
      ((centeredImageCoords_atPoint i p overk j inside a).trans
        ((Scheme.ΓSpecIso (.of k)).hom.hom.map_zero).symm)
  apply (Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff p i L v).2
  rw [Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom p M (by simp)]
  have sh := pullbackSectionHom_map p M ⊤ U le_top ⊤ inside (by simp) (pullbackGlobalSections i L v)
  rw [←sh]
  change pullbackSectionHom p M U ⊤ inside (res (pullbackGlobalSections i L v)) = 0
  rw [onU,pullbackSectionHom_smul,value0,zero_smul]

set_option maxHeartbeats 650000 in
/-- The specified centered tuple is free at every scheme point off the fibre
and vanishes on every scheme test that factors through the marked point. -/
theorem centeredHyperplanes_fibre {k : Type u} [Field k] [IsAlgClosed k] {m : ℕ}
    {X Y : Scheme.{u}} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (f : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (p : Spec (.of k) ⟶ Y)
    (overk : p ≫ i ≫ projToSpecCoeff k m = 𝟙 _) (j : Fin (m+1)) (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart i j) :
    let c := imageCoordinateValues i j p inside
    let y := i (p (IsLocalRing.closedPoint k))
    let L := twistOne k m
    let G := (Scheme.Modules.pullback f).obj L
    letI : Stacks.Ample.IsInvertibleModule X G := isInvertible_pullbackObj f L
    (∀ x : X, (∃ a, x ∈ nonvanishingOpen X G (centeredHyperplaneSections f j c a)) ↔ f x ≠ y) ∧
    (∀ {T : Scheme.{u}} (r : T ⟶ X) (b : T ⟶ Spec (.of k)), r ≫ f = b ≫ p ≫ i →
      ∀ a, pullbackGlobalSections r G (centeredHyperplaneSections f j c a) = 0) ∧
    ∀ {T : Scheme.{u}} (r : T ⟶ X) (b : T ⟶ Spec ((AlgebraicGeometry.Proj
      (polyGrading k m)).residueField y)), r ≫ f = b ≫ (AlgebraicGeometry.Proj
        (polyGrading k m)).fromSpecResidueField y →
      ∀ a, pullbackGlobalSections r G (centeredHyperplaneSections f j c a) = 0 := by
  classical
  let c := imageCoordinateValues i j p inside
  let P := AlgebraicGeometry.Proj (polyGrading k m)
  let w : Spec (.of k) ⟶ P := p ≫ i
  let o := IsLocalRing.closedPoint k
  let y := w o
  let L := twistOne k m
  let G := (Scheme.Modules.pullback f).obj L
  letI : Stacks.Ample.IsInvertibleModule X G := isInvertible_pullbackObj f L
  letI : IsProper (projToSpecCoeff k m) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k m
  have closed : IsClosed ({y} : Set P) :=
    (isClosed_and_finrank_residueField_of_section (projToSpecCoeff k m) w
      ((Category.assoc _ _ _).trans overk) o).1
  have pivot : (MvPolynomial.X j : MvPolynomial (Fin (m+1)) k) ∉ y.asHomogeneousIdeal :=
    inside (show o ∈ (⊤ : (Spec (.of k)).Opens) from trivial)
  have point (a : Fin m) : pullbackGlobalSections w L (formSection (centeredHyperplane j c a)) = 0 :=
    centeredHyperplane_vanish_atPoint i p overk j inside a
  have through (a : Fin m) : (centeredHyperplane j c a).val ∈ y.asHomogeneousIdeal := by
    by_contra missing
    have nv := (mem_nonvanishingOpen_formSection_iff (centeredHyperplane j c a) y).2 missing
    let G' := (Scheme.Modules.pullback w).obj L
    letI : Stacks.Ample.IsInvertibleModule (Spec (.of k)) G' := isInvertible_pullbackObj _ _
    have nv' : o ∈ nonvanishingOpen (Spec (.of k)) G'
        (pullbackGlobalSections w L (formSection (centeredHyperplane j c a))) := by
      rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
      exact nv
    change o ∈ Stacks.Ample.nonvanishingLocus G' _ at nv'
    rw [point a,Stacks.Ample.nonvanishingLocus_zero] at nv'
    exact nv'.elim
  refine ⟨?_,?_,?_⟩
  · intro x
    have each (a : Fin m) : x ∈ nonvanishingOpen X G (centeredHyperplaneSections f j c a) ↔
        (centeredHyperplane j c a).val ∉ (f x).asHomogeneousIdeal :=
      (Iff.of_eq (congrArg (fun V : X.Opens => x ∈ V)
        (Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections
          f L (formSection (centeredHyperplane j c a))))).trans
          (mem_nonvanishingOpen_formSection_iff (centeredHyperplane j c a) (f x))
    have yval : y = i (p (IsLocalRing.closedPoint k)) := rfl
    have cut := centeredHyperplanes_cut_point j c y closed pivot through (f x)
    refine (exists_congr each).trans ⟨?_,?_⟩
    · rintro ⟨a,away⟩ hxy
      exact away ((cut.mpr (hxy.trans yval.symm)) a)
    · intro hxy
      exact not_forall.mp (fun all => hxy ((cut.mp all).trans yval))
  · intro T r b fac a
    let σ := formSection (centeredHyperplane j c a)
    apply (Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff r f L σ).1
    rw [fac]
    exact Stacks.Divisors.pullbackGlobalSections_comp_eq_zero b w L σ (point a)
  · intro T r b fac a
    let σ := formSection (centeredHyperplane j c a)
    letI : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L :=
      AlgebraicGeometry.InvertibleSheafGeneral.isInvertible_of_isInvertibleModule L
    have support : y ∈ (zeroScheme P L σ).support := by
      by_contra h
      have nv := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L σ y).mpr h
      exact (mem_nonvanishingOpen_formSection_iff (centeredHyperplane j c a) y).mp nv (through a)
    have zero := projected_vanishes_on_residue_point L σ y support
    apply (Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff r f L σ).1
    rw [fac]
    exact Stacks.Divisors.pullbackGlobalSections_comp_eq_zero b (P.fromSpecResidueField y) L σ zero

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjectiveSpaceCoordinateSquare
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges

universe u v

namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In polynomial projective coordinates the generic values of the actual section
ratios come from the functions on the image chart. -/
theorem projected_polynomial_ratios_trdeg_le_image {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    {G : X.Modules} [Stacks.Ample.IsInvertibleModule X G] {n : ℕ}
    (s : Fin (n+1) → Γ(G,⊤)) (gen : GeneratesStalks s) (o : Fin (n+1))
    [Nonempty (nvCover s o)] :
    letI := (projectedGenericCoefficients p).toAlgebra
    (Cardinal.toENat (Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun i =>
      X.germToFunctionField (nvCover s o) (ratio s o i)))) : WithBot ℕ∞) ≤
      topologicalKrullDim (closure (Set.range (toPolynomialModel s gen p))) := by
  let g := toPolynomialModel s gen p
  let V := Proj.basicOpen (polyGrading k n) (MvPolynomial.X o)
  let a := fun i => (Proj.awayToSection (polyGrading k n) (MvPolynomial.X o)).hom
    (coordFracAt k n o i)
  let inc := nvCover_le_preimage_basicOpen_toPolynomialModel s gen p o
  let W := nvCover s o
  letI : Nonempty W := inferInstanceAs (Nonempty (nvCover s o))
  letI := (projectedGenericCoefficients p).toAlgebra
  let rank (c : Fin (n+1) → X.functionField) : WithBot ℕ∞ :=
    ↑(Cardinal.toENat (Algebra.trdeg k (IntermediateField.adjoin k (Set.range c))))
  letI : IsProper (projToSpecCoeff k n) :=
    Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k n
  have compare : (fun i => X.germToFunctionField W (g.appLE V W inc (a i))) =
      (fun i => X.germToFunctionField W (ratio s o i)) := funext fun i =>
    congrArg (fun z : Γ(X,W) => X.germToFunctionField W z)
      (appLE_coordFracAt_chart s gen p o i)
  have h : rank (fun i => X.germToFunctionField W (g.appLE V W inc (a i))) ≤
      topologicalKrullDim (closure (Set.range g)) :=
    projected_chart_functions_trdeg_le_image p (projToSpecCoeff k n) g
      (toPolynomialModel_comp_projToSpecCoeff s gen p) V W inc a
  exact (congrArg rank compare).symm.le.trans h

private theorem projected_tuple_polynomial_map {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (G : X.Modules) [Stacks.Ample.IsInvertibleModule X G]
    {n : ℕ} (s : Fin (n+1) → Γ(G,⊤))
    (free : ⨆ a : Fin (n+1) → k, nonvanishingOpen X G (systemSection s a) = ⊤) :
    ∃ gen : GeneratesStalks s,
      projectedGeneratedMap (Pi.basisFun k (Fin (n+1))) G (systemSection s) free =
        toPolynomialModel s gen (X ↘ Spec (.of k)) := by
  classical
  let b := Pi.basisFun k (Fin (n+1))
  let v := systemSection (k := k) s
  let t := basisSections b v
  have same : t = s := by
    funext i
    simp [t,b,v,basisSections,Pi.basisFun_apply,systemSection,Fintype.linearCombination_apply_single]
  let gen := generatesStalks_basisSections b v free
  have m := congrArg (fun f => f ≫
    (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k n).iso.hom)
    (morphismOfGeneratingSections_comp_basisProjectiveSpaceOfModuleIso b v free)
  have mt : projectedGeneratedMap b G v free = toPolynomialModel t gen (X ↘ Spec (.of k)) := by
    simpa only [projectedGeneratedMap,toPolynomialModel,basisProjectiveSpaceOfModuleIso_hom_left,
      Category.assoc,Iso.inv_hom_id,Category.comp_id] using m
  let hs : GeneratesStalks s := same ▸ gen
  refine ⟨hs,mt.trans ?_⟩
  have eq : ∀ (t' : Fin (n+1) → Γ(G,⊤)) (e : t = t') (h' : GeneratesStalks t'),
      toPolynomialModel t gen (X ↘ Spec (.of k)) = toPolynomialModel t' h' (X ↘ Spec (.of k)) := by
    rintro _ rfl _
    rfl
  exact eq s same hs

/-- For members of an actual free subsystem, the transcendence degree of the
projective ratios is bounded by the dimension used by the Bertini theorem. -/
theorem projected_tuple_ratios_trdeg_le_image {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))]
    (G : X.Modules) [Stacks.Ample.IsInvertibleModule X G] {n : ℕ}
    (s : Fin (n+1) → Γ(G,⊤))
    (free : ⨆ a : Fin (n+1) → k, nonvanishingOpen X G (systemSection s a) = ⊤)
    (o : Fin (n+1)) [Nonempty (nvCover s o)] :
    letI := (projectedGenericCoefficients (X ↘ Spec (.of k))).toAlgebra
    (Cardinal.toENat (Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun i =>
      X.germToFunctionField (nvCover s o) (ratio s o i)))) : WithBot ℕ∞) ≤
      topologicalKrullDim (closure (Set.range
        (morphismOfGeneratingSections k (Fin (n+1) → k) G (systemSection s) free))) := by
  obtain ⟨gen,hg⟩ := projected_tuple_polynomial_map G s free
  have h := projected_polynomial_ratios_trdeg_le_image (X ↘ Spec (.of k)) s gen o
  rw [← hg,projectedGeneratedMap_imageDimension] at h
  exact h

set_option maxHeartbeats 650000 in
/-- In any local frame of a line bundle, generic section ratios are quotients
of the two coordinate functions, even when their nonvanishing charts differ. -/
theorem projected_germ_ratio_in_frame {X : Scheme.{u}} [IsIntegral X]
    (G : X.Modules) [Stacks.Ample.IsInvertibleModule X G] {ι : Type v}
    (s : ι → Γ(G,⊤))
    (W : X.Opens) [hw : Nonempty W] (w : Γ(G,⊤)) (frame : W ≤ nvOpen G w)
    (x : ι → Γ(X,W)) (coordinates : ∀ i, x i • resT W w = resT W (s i))
    (o : ι) (nz : x o ≠ 0) :
    ∃ he : Nonempty (nvCover s o),
      letI := he
      ∀ i, X.germToFunctionField (nvCover s o) (ratio s o i) =
        X.germToFunctionField W (x i) / X.germToFunctionField W (x o) := by
  classical
  have nsec : s o ≠ 0 := by
    intro hz
    apply nz
    apply eq_of_smul_eq_smul w frame
    rw [coordinates,hz,zero_smul]
    exact map_zero _
  have hopen := nonempty_nonvanishingLocus_of_ne_zero G (s o) nsec
  rw [nonvanishingLocus_sectionsOfTop_eq] at hopen
  letI he : Nonempty (nvCover s o) := by
    obtain ⟨c,hc⟩ := hopen
    exact ⟨⟨c,hc⟩⟩
  refine ⟨he,?_⟩
  let V := nvCover s o
  let B := W ⊓ V
  have genericMem (U : X.Opens) [hU : Nonempty U] : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  have hB : genericPoint X ∈ B := ⟨genericMem W,genericMem V⟩
  letI : Nonempty B := ⟨⟨_,hB⟩⟩
  let r := fun i => ratio s o i
  have coordinateB (i) : resO (show B ≤ W from inf_le_left) (x i) • resT B w =
      resT B (s i) := by
    have h := congrArg (resM (show B ≤ W from inf_le_left)) (coordinates i)
    simpa only [resM_smul,resM_resT] using h
  have mul (i) : resO (show B ≤ V from inf_le_right) (r i) *
      resO (show B ≤ W from inf_le_left) (x o) = resO (show B ≤ W from inf_le_left) (x i) := by
    apply eq_of_smul_eq_smul w ((show B ≤ W from inf_le_left).trans frame)
    rw [mul_smul,coordinateB,coordinateB]
    exact resO_ratio_smul s (show B ≤ nvCover s o from inf_le_right) i
  have ratios (i) : X.germToFunctionField W (x i) / X.germToFunctionField W (x o) =
      X.germToFunctionField V (r i) := by
    have n0 : X.germToFunctionField W (x o) ≠ 0 :=
      fun he => nz (X.germToFunctionField_injective W (he.trans (map_zero _).symm))
    apply (div_eq_iff n0).mpr
    have he := congrArg (fun q : Γ(X,B) => X.germToFunctionField B q) (mul i)
    simpa only [map_mul,Scheme.germToFunctionField,resO,X.presheaf.germ_res_apply] using he.symm
  exact fun i => (ratios i).symm

/-- Express the sections on a nonempty open in a single actual frame. The
transcendence degree of the direction field of their affine coefficients is
bounded by the dimension of the image of the whole system. -/
theorem projected_affine_directions_trdeg_le_image {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))]
    (G : X.Modules) [Stacks.Ample.IsInvertibleModule X G] {n : ℕ}
    (s : Fin (n+1) → Γ(G,⊤))
    (free : ⨆ a : Fin (n+1) → k, nonvanishingOpen X G (systemSection s a) = ⊤)
    (W : X.Opens) [hw : Nonempty W] (w : Γ(G,⊤)) (frame : W ≤ nvOpen G w)
    (x : Fin (n+1) → Γ(X,W)) (coordinates : ∀ i, x i • resT W w = resT W (s i))
    (o : Fin (n+1)) (nz : x o ≠ 0) :
    letI := (projectedGenericCoefficients (X ↘ Spec (.of k))).toAlgebra
    (Cardinal.toENat (Algebra.trdeg k
      (directionField k (fun i => X.germToFunctionField W (x i)) o)) : WithBot ℕ∞) ≤
      topologicalKrullDim (closure (Set.range
        (morphismOfGeneratingSections k (Fin (n+1) → k) G (systemSection s) free))) := by
  obtain ⟨he,compare⟩ := projected_germ_ratio_in_frame G s W w frame x coordinates o nz
  letI := he
  letI := (projectedGenericCoefficients (X ↘ Spec (.of k))).toAlgebra
  let rank (c : Fin (n+1) → X.functionField) : WithBot ℕ∞ :=
    ↑(Cardinal.toENat (Algebra.trdeg k (IntermediateField.adjoin k (Set.range c))))
  have hu : (fun i => X.germToFunctionField (nvCover s o) (ratio s o i)) =
      (fun i => X.germToFunctionField W (x i) / X.germToFunctionField W (x o)) := funext compare
  exact (congrArg rank hu).symm.le.trans (projected_tuple_ratios_trdeg_le_image G s free o)

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open Stacks.ProjectiveChart Stacks.ProjectiveFromSections

universe u v

namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On the full preimage of the pivot chart the centered sections are the
pullbacks of the actual translated affine coordinates times the pivot section.
The same statement holds for the supplied isomorphism to the polarization. -/
theorem centeredHyperplaneSections_pulled_frame {k : Type u} [Field k] {m : ℕ}
    {X Y : Scheme.{u}} (f : X ⟶ Y) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (j : Fin (m+1)) (c : Fin m → k) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (e : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k m) 1) ≅ H) :
    let U := subschemeChart i j
    let W := f ⁻¹ᵁ U
    let s : Fin m → Γ(H,⊤) := fun a => e.hom.app ⊤ (centeredHyperplaneSections (f ≫ i) j c a)
    ∃ w : Γ(H,⊤), W ≤ nvOpen H w ∧ ∀ a,
      f.app U (centeredImageCoords i j c a) • resT W w = resT W (s a) := by
  intro U W s
  let g := f ≫ i
  let L : (AlgebraicGeometry.Proj (polyGrading k m)).Modules :=
    twistingSheaf (polyGrading k m) (1 : ℤ)
  let M := (Scheme.Modules.pullback g).obj L
  let F : polyGrading k m 1 := ⟨MvPolynomial.X j,X_mem_one k m j⟩
  let w₀ : Γ(M,⊤) := pullbackGlobalSections g L (degreeSection (polyGrading k m) 1 F)
  have nframe : W ≤ nvOpen H (e.hom.app ⊤ w₀) := by
    intro x hx
    change x ∈ Stacks.Ample.nonvanishingLocus H (e.hom.app ⊤ w₀)
    rw [Stacks.Ample.nonvanishingLocus_congr]
    change x ∈ Stacks.Ample.nonvanishingLocus _ (pullbackGlobalSections g L
      (degreeSection (polyGrading k m) 1 F))
    rw [← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
    exact (Set.ext_iff.mp
      (Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
        (polyGrading k m) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (m+1)) k)
        (d := 1) Nat.one_pos 1 F) (g x)).mpr hx
  refine ⟨e.hom.app ⊤ w₀,nframe,?_⟩
  have natural (t : Γ(M,⊤)) : e.hom.app W (resT W t) = resT W (e.hom.app ⊤ t) :=
    PresheafOfModules.app_resLE e.hom.val le_top t
  intro a
  let z : Γ(M,⊤) := centeredHyperplaneSections g j c a
  have same : chartPresentation g j (dehomCoeff k j (centeredHyperplane j c a).val) =
      f.app U (centeredImageCoords i j c a) := by
    change f.app U (chartPresentation i j (dehomCoeff k j (centeredHyperplane j c a).val)) = _
    rw [centeredHyperplane_chartPresentation]
  have c₀ : resT W z = f.app U (centeredImageCoords i j c a) • resT W w₀ := by
    rw [← same]
    exact imageLinearForm_on_standardChart g j (centeredHyperplane j c a)
  change _ = resT W (e.hom.app ⊤ z)
  let b : Γ(X,W) := f.app U (centeredImageCoords i j c a)
  exact (congrArg (fun v : Γ(H,W) => b • v) (natural w₀).symm).trans
    ((Scheme.Modules.Hom.app_smul e.hom b (resT W w₀)).symm.trans
      ((congrArg (fun v : Γ(M,W) => e.hom.app W v) c₀.symm).trans (natural z)))

/-- The ratio of two actual pulled-back centered hyperplane sections on the
original source is exactly the quotient of the corresponding translated
affine chart functions in the common function field. This also applies to a
nonempty open source via its dominant composite morphism. -/
theorem centeredHyperplaneSections_generic_ratio {k : Type u} [Field k] {m : ℕ}
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1))
    [hU : Nonempty (subschemeChart i j)] (c : Fin m → k)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (e : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k m) 1) ≅ H)
    (o : Fin m) (den : centeredImageCoords i j c o ≠ 0) :
    let U := subschemeChart i j
    let a := (dominantFunctionFieldMap f).comp (Y.germToFunctionField U).hom
    let s : Fin m → Γ(H,⊤) := fun l => e.hom.app ⊤ (centeredHyperplaneSections (f ≫ i) j c l)
    ∃ he : Nonempty (nvCover s o),
      letI := he
      ∀ l, X.germToFunctionField (nvCover s o) (ratio s o l) =
        a (centeredImageCoords i j c l) / a (centeredImageCoords i j c o) := by
  intro U a s
  let W := f ⁻¹ᵁ U
  let x := centeredImageCoords i j c
  have hUne : (U : Set Y).Nonempty := hU.elim fun y => ⟨y.1, y.2⟩
  have hy : genericPoint Y ∈ U := ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
    (by simpa only [Set.univ_inter] using hUne)
  have fg : f (genericPoint X) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  have hx : genericPoint X ∈ W := (show f (genericPoint X) ∈ U from fg.symm ▸ hy)
  letI : Nonempty W := ⟨⟨_,hx⟩⟩
  have eqn (l) : a (x l) = X.germToFunctionField W (f.app U (x l)) := by
    exact (dominantFunctionFieldMap_germToFunctionField_of_mem f (genericPoint X) U hx W hx
      le_rfl (x l)).trans (congrArg (fun r : Γ(X,W) => X.germToFunctionField W r)
        (ConcreteCategory.congr_hom (f.appLE_eq_app (U := U)) (x l)))
  have n : f.app U (x o) ≠ 0 := by
    intro hz
    have za : a (x o) = 0 := (eqn o).trans ((congrArg (fun r : Γ(X,W) =>
      X.germToFunctionField W r) hz).trans (map_zero _))
    apply den
    have inj : Function.Injective a :=
      (dominantFunctionFieldMap f).injective.comp (Y.germToFunctionField_injective U)
    exact inj (za.trans (map_zero a).symm)
  obtain ⟨w,hw,coord⟩ := centeredHyperplaneSections_pulled_frame f i j c H e
  obtain ⟨he,hr⟩ := projected_germ_ratio_in_frame H s W w hw (fun l => f.app U (x l)) coord o n
  refine ⟨he,fun l => ?_⟩
  exact (hr l).trans (congrArg₂ (fun v z : X.functionField => v / z) (eqn l).symm (eqn o).symm)

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.ProjectiveChart Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 900000 in
/-- On a dominant source where the hyperplanes through the specified point
generate, their projective image has at least the dimension of the smooth
finite degree-one source. The lower bound is derived from the actual equations
in the pivot chart, with no dimension assumption on the projected system. -/
theorem centeredSystem_imageDimension_ge_source
    {k : Type u} [Field k] [IsAlgClosed k] {X Y T : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral T] [T.Over (Spec (.of k))]
    {n m : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (m+1))) [IsClosedImmersion i]
    (nd : Function.Injective (pullbackSectionTop i (twistingSheaf (polyGrading k (m+1)) 1)))
    (f : X ⟶ Y) [IsDominant f] [IsFinite f] [Smooth (f ≫ i ≫ projToSpecCoeff k (m+1))]
    (degree : degreeOver f = 1) (dimension : topologicalKrullDim X = (n : WithBot ℕ∞)) (more : n < m+1)
    (g : T ⟶ Y) [IsDominant g] (overT : g ≫ i ≫ projToSpecCoeff k (m+1) = T ↘ Spec (.of k))
    (y : Spec (.of k) ⟶ Y) (overY : y ≫ i ≫ projToSpecCoeff k (m+1) = 𝟙 _)
    (j : Fin (m+1+1)) (inside : ⊤ ≤ y ⁻¹ᵁ subschemeChart i j)
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L]
    (pol : (Scheme.Modules.pullback (g ≫ i)).obj (twistingSheaf (polyGrading k (m+1)) 1) ≅ L) :
    let c := imageCoordinateValues i j y inside
    let s : Fin (m+1) → Γ(L,⊤) := fun t => pol.hom.app ⊤ (centeredHyperplaneSections (g ≫ i) j c t)
    ∀ free : ⨆ a : Fin (m+1) → k, nonvanishingOpen T L (systemSection s a) = ⊤,
      topologicalKrullDim X ≤ topologicalKrullDim (closure (Set.range
        (morphismOfGeneratingSections k (Fin (m+1) → k) L (systemSection s) free))) := by
  classical
  intro c s free
  let q := i ≫ projToSpecCoeff k (m+1)
  let U := subschemeChart i j
  let x := centeredImageCoords i j c
  letI : Nonempty U := ⟨⟨y (IsLocalRing.closedPoint k),inside (show IsLocalRing.closedPoint k ∈ ⊤ from trivial)⟩⟩
  letI := (projectionChartCoefficients q U).hom.toAlgebra
  letI := (projectedGenericCoefficients (T ↘ Spec (.of k))).toAlgebra
  obtain ⟨_,spans,ind⟩ := rationalPoint_centeredChartCoordinates i nd y overY j inside
  let o : Fin (m+1) := 0
  obtain ⟨den,ratios⟩ := centeredHyperplaneSections_generic_ratio g i j c L pol o (ind.ne_zero o)
  letI : Nonempty (nvCover s o) := den
  let W := g ⁻¹ᵁ U
  have hη : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))
  have imageη : g (genericPoint T) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  have hW : genericPoint T ∈ W := by change g (genericPoint T) ∈ U; rwa [imageη]
  letI : Nonempty W := ⟨⟨_,hW⟩⟩
  have aff : IsAffineOpen U := (isAffineOpen_subschemeChart i j)
  have full := degreeOneChart_directionDimension_onDominant q f degree g _ overT U aff
    W le_rfl dimension x o more spans ind
  have eq (t) := dominantFunctionFieldMap_germToFunctionField_of_mem g (genericPoint T) U hW W hW le_rfl (x t)
  have actual : (fun t => T.germToFunctionField W (g.appLE U W le_rfl (x t)) /
      T.germToFunctionField W (g.appLE U W le_rfl (x o))) =
      (fun t => T.germToFunctionField (nvCover s o) (ratio s o t)) := by
    funext t
    rw [← eq t,← eq o]
    exact (ratios t).symm
  change (Cardinal.toENat (Algebra.trdeg k (IntermediateField.adjoin k
    (Set.range fun t => T.germToFunctionField W (g.appLE U W le_rfl (x t)) /
      T.germToFunctionField W (g.appLE U W le_rfl (x o))))) : WithBot ℕ∞) = topologicalKrullDim X at full
  rw [actual] at full
  exact full.ge.trans (projected_tuple_ratios_trdeg_le_image L s free o)

end FanoThreefolds.PanelE
end
