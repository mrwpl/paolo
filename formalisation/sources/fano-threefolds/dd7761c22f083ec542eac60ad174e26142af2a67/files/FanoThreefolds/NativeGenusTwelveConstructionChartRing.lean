import FanoThreefolds.NativeGenusTwelveConstructionChartComparison
import StacksFrontier.AlgebraicGeometry.ChartDictionary.Basic
import StacksFrontier.AlgebraicGeometry.ProjTwistChain.Sections
import StacksFrontier.AlgebraicGeometry.ProjTwistPinnedChart.Pinning
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjTwistPinnedChart
open Stacks.ProjGlobalSectionsAppTop Stacks.ProjectiveSpaceChartRatio
universe u

namespace FanoThreefolds.PanelE.GenusTwelve
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

/-- Read a coordinate on a chart with normalized pivot, over any coefficient ring. -/
theorem read_normalized_coordinate {R : Type u} [CommRing R] {T : Scheme.{u}} {n : ℕ}
    (g : T ⟶ AlgebraicGeometry.Proj (polyGrading R n))
    (f : MvPolynomial (Fin (n+1)) R →+* Γ(T,⊤))
    (hf : (HomogeneousIdeal.irrelevant (polyGrading R n)).toIdeal.map f = ⊤)
    (eqn : g = Proj.fromOfGlobalSections (polyGrading R n) f hf)
    (t i : Fin (n+1)) (pivot : f (X t) = 1)
    (inside : ⊤ ≤ g ⁻¹ᵁ Proj.basicOpen (polyGrading R n) (X t)) :
    g.appLE (Proj.basicOpen (polyGrading R n) (X t)) ⊤ inside
      (sectionsChartEquiv R t (dehomCoeff R t (X i))) = f (X i) := by
  have ht : ⊤ ≤ T.basicOpen (f (X t)) := by rw [pivot, Scheme.basicOpen_one]
  have hi : X i ∈ polyGrading R n (1 • 1) := by simpa using X_mem_degree_one R i
  rw [sectionsChartEquiv_dehomCoeff R t 1 (X i) hi]
  refine (appLE_awayToSection_fromOfGlobalSections (polyGrading R n) f hf one_pos
    (X_mem_degree_one R t) eqn inside ht
    (HomogeneousLocalization.Away.mk (polyGrading R n) (X_mem_degree_one R t) 1 (X i) hi)).trans ?_
  rw [projAwayHom_mk_of_app_eq_one (polyGrading R n) f (X_mem_degree_one R t) pivot 1 (X i) hi,
    resTop_resTop ht]
  change (T.presheaf.map (𝟙 (Opposite.op (⊤ : T.Opens)))).hom (f (X i)) = f (X i)
  simp

variable (R : Type u) [CommRing R] (q : Column)

abbrev Polys := MvPolynomial (ChartVars.{u} q) R
abbrev chartSpec := Spec (.of (Polys R q))

def specChartIso : chartSpec R q ≅ (ambientChart R q).toScheme :=
  (AffineSpace.SpecIso (ChartVars.{u} q) (.of R)).symm ≪≫
    Classical.choose (exists_ambientChartIso R q)

abbrev chartBase := Spec.map (CommRingCat.ofHom (C : R →+* Polys R q))

@[reassoc] theorem specChartIso_over :
    (specChartIso R q).hom ≫ (ambientChart R q).ι ≫ base R = chartBase R q := by
  rw [specChartIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    (Classical.choose_spec (exists_ambientChartIso R q)).1, AffineSpace.SpecIso_inv_over]

abbrev chartFamily : chartSpec R q ⟶ QuotientChart q :=
  (AffineSpace.SpecIso (ChartVars.{u} q) (.of R)).inv ≫
    AffineSpace.toSpecMvPoly (ChartVars.{u} q) (Spec (.of R))

theorem specChartIso_family :
    (specChartIso R q).hom ≫ (ambientChart R q).ι ≫ toGrassmannian R =
      chartFamily R q ≫ Grassmannian.chart 4 7 q := by
  rw [specChartIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    (Classical.choose_spec (exists_ambientChartIso R q)).2, chartFamily, Category.assoc]

def chartRing : Γ(ambient R, ambientChart R q) ≃+* Polys R q :=
  (ambientChart R q).topIso.symm.commRingCatIsoToRingEquiv.trans
    ((Scheme.Γ.mapIso (specChartIso R q).op).commRingCatIsoToRingEquiv.trans
      (Scheme.ΓSpecIso (.of _)).commRingCatIsoToRingEquiv)

def substitution : MvPolynomial (Fin orderedDimension) R →+* Polys R q :=
  (chartRing R q).toRingHom.comp (chartPresentation (embedding R) (position q))

theorem substitution_surjective : Function.Surjective (substitution R q) :=
  (chartRing R q).surjective.comp (chartPresentation_surjective _ _)

private theorem read_on_open {S : Scheme.{u}} (g : ambient R ⟶ S)
    (V : S.Opens) (h : ambientChart R q ≤ g ⁻¹ᵁ V)
    (hg : ⊤ ≤ ((specChartIso R q).hom ≫ (ambientChart R q).ι ≫ g) ⁻¹ᵁ V) :
    g.appLE V (ambientChart R q) h ≫ (ambientChart R q).topIso.inv ≫
      (specChartIso R q).hom.appTop =
      ((specChartIso R q).hom ≫ (ambientChart R q).ι ≫ g).appLE V ⊤ hg := by
  let U := ambientChart R q
  have a := Scheme.Hom.appLE_comp_appLE U.ι g V U ⊤ h U.ι_preimage_self.ge
  rw [Stacks.ChartDictionary.ι_appLE_top] at a
  rw [← Category.assoc, a, ← Stacks.AlgebraicGeometry.ProjTwistChain.appLE_top_top _ le_top]
  exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _

theorem substitution_C (r : R) : substitution R q (C r) = C r := by
  let e := specChartIso R q
  let U := ambientChart R q
  let g := base R
  let b := (Scheme.ΓSpecIso (.of R)).inv.hom r
  change chartRing R q (chartPresentation (embedding R) _ (C r)) = _
  rw [chartPresentation_C]
  let read := (Scheme.ΓSpecIso (.of (Polys R q))).commRingCatIsoToRingEquiv
  change read ((g.appLE ⊤ U le_top ≫ U.topIso.inv ≫ e.hom.appTop).hom b) = _
  let p := e.hom ≫ U.ι ≫ g
  have htop : (⊤ : (chartSpec R q).Opens) ≤ p ⁻¹ᵁ ⊤ := by simp
  have triangle : g.appLE ⊤ U le_top ≫ U.topIso.inv ≫ e.hom.appTop =
      (Spec.map (CommRingCat.ofHom (C : R →+* Polys R q))).appTop :=
    (read_on_open R q g ⊤ le_top htop).trans
      ((Stacks.AlgebraicGeometry.ProjTwistChain.appLE_top_top p htop).trans
        (congrArg Scheme.Hom.appTop (specChartIso_over R q)))
  rw [triangle]
  change read (((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom
    (C : R →+* Polys R q))).appTop).hom r) = C r
  rw [← Scheme.ΓSpecIso_inv_naturality]
  change (Scheme.ΓSpecIso (.of (Polys R q))).hom
    ((Scheme.ΓSpecIso (.of (Polys R q))).inv (C r)) = C r
  simp

def universalFrame : Frame (Polys R q) :=
  Grassmannian.chartMatrix (k := 4) (n := 7) q X

abbrev minorSections := Grassmannian.pluckerSections (k := 4) (n := 7) q (chartFamily R q)

theorem minorSections_read (v : Column) :
    (Scheme.ΓSpecIso (.of (Polys R q))).hom (minorSections R q (position v)) =
      Grassmannian.plucker (universalFrame R q) v := by
  let r := (Scheme.ΓSpecIso (.of (Polys R q))).hom.hom
  let x := AffineSpace.toSpecMvPolyIntEquiv (ChartVars.{u} q) (chartFamily R q)
  have xeq : (fun j => r (x j)) = (X : ChartVars.{u} q → Polys R q) := by
    funext j
    have eqn : x j = (Scheme.ΓSpecIso (.of (Polys R q))).inv (X j) :=
      AffineSpace.SpecIso_inv_appTop_coord _ j
    rw [eqn]
    exact CategoryTheory.ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (Polys R q))).inv_hom_id (X j)
  unfold minorSections Grassmannian.pluckerSections position
  rw [Equiv.symm_apply_apply]
  change r (Grassmannian.plucker (Grassmannian.chartMatrix (k := 4) (n := 7) q x) v) = _
  rw [← Grassmannian.plucker_map, ← Grassmannian.chartMatrix_map, xeq]
  rfl

theorem specChartIso_coordinates :
    (specChartIso R q).hom ≫ (ambientChart R q).ι ≫ embedding R =
      Proj.fromOfGlobalSections (polyGrading R orderedDimension)
        (eval₂Hom (baseRingHom (chartBase R q)) (minorSections R q))
        (map_irrelevant_eval₂Hom_eq_top (baseRingHom (chartBase R q)) (minorSections R q)
          (Grassmannian.span_pluckerSections (k := 4) (n := 7) q (chartFamily R q))) := by
  have span := Grassmannian.span_pluckerSections (k := 4) (n := 7) q (chartFamily R q)
  apply hom_ext_polynomialModel
  · simp only [Category.assoc]
    exact (specChartIso_over R q).trans ((fromOfGlobalSections_comp_projToSpecCoeff
      (baseRingHom (chartBase R q)) (minorSections R q) span).trans
        (toSpecΓ_SpecMap_baseRingHom (chartBase R q))).symm
  · rw [fromOfGlobalSections_comp_coordinateProjMap]
    let g := (specChartIso R q).hom
    let U := ambientChart R q
    change (g ≫ U.ι ≫ embedding R) ≫ orderedProjection R = _
    rw [Category.assoc, Category.assoc, ← toGrassmannian_plucker,
      ← Category.assoc U.ι, ← Category.assoc g, specChartIso_family,
      Category.assoc, Grassmannian.chart_comp_pluckerMap, Grassmannian.comp_chartPluckerMap]

/-- Every ordered normalized projective coordinate is the literal minor of
the universal affine frame over the original coefficient ring. -/
theorem substitution_dehom_X (v : Column) :
    substitution R q (dehomCoeff R (position q) (X (position v))) =
      Grassmannian.plucker (universalFrame R q) v := by
  let U := ambientChart R q
  let j := embedding R
  let V := Proj.basicOpen (polyGrading R orderedDimension) (X (position q))
  let e := specChartIso R q
  let a := e.hom ≫ U.ι ≫ j
  have hv : ⊤ ≤ a ⁻¹ᵁ V := by
    simp only [a, Scheme.Hom.comp_preimage]
    change ⊤ ≤ e.hom ⁻¹ᵁ (U.ι ⁻¹ᵁ U)
    rw [U.ι_preimage_self]
    exact le_rfl
  have app : j.app V = j.appLE V U le_rfl := j.app_eq_appLE
  have key : j.app V ≫ U.topIso.inv ≫ e.hom.appTop = a.appLE V ⊤ hv :=
    (congrArg (fun f => f ≫ U.topIso.inv ≫ e.hom.appTop) app).trans
      (read_on_open R q j V le_rfl hv)
  let f := eval₂Hom (baseRingHom (chartBase R q)) (minorSections R q)
  have pivot : f (X (position q)) = 1 := by
    rw [show f (X (position q)) = minorSections R q (position q) from eval₂Hom_X' _ _ _]
    exact Grassmannian.pluckerSections_self (k := 4) (n := 7) q (chartFamily R q)
  let z := sectionsChartEquiv R (position q) (dehomCoeff R (position q) (X (position v)))
  have coord : a.appLE V ⊤ hv z = minorSections R q (position v) :=
    (read_normalized_coordinate a f (map_irrelevant_eval₂Hom_eq_top (baseRingHom (chartBase R q))
      (minorSections R q) (Grassmannian.span_pluckerSections (k := 4) (n := 7) q (chartFamily R q)))
      (specChartIso_coordinates R q) (position q) (position v) pivot hv).trans (eval₂Hom_X' _ _ _)
  change (Scheme.ΓSpecIso (.of (Polys R q))).hom
    ((j.app V ≫ U.topIso.inv ≫ e.hom.appTop).hom z) = _
  rw [key]
  exact (congrArg (fun y => (Scheme.ΓSpecIso (.of (Polys R q))).hom y) coord).trans
    (minorSections_read R q v)

end
end FanoThreefolds.PanelE.GenusTwelve
