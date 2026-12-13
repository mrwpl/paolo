import FanoThreefolds.PanelBPluckerChartIdeal
import FanoThreefolds.PanelBPluckerMap
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.PolynomialModel
import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjectiveCoordinates

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.SectionsToProjectiveSpace
open Stacks.ProjectiveSpaceChartRatio
universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

theorem comp_chartNine {T : Scheme.{u}} (c : Column) (g : T ⟶ Chart c) :
    g ≫ chartNine c = toProjectiveSpaceAtUniverse (tenSections c g) (span_tenSections c g) := by
  apply (cancel_mono (signedEmbedding (ULift.{u} ℤ))).mp
  exact (Category.assoc g (chartNine c) (signedEmbedding (ULift.{u} ℤ))).trans
    ((congrArg (g ≫ ·) (chartNine_signed c)).trans
      ((Grassmannian.comp_chartPluckerMap (k := 3) (n := 5) c g).trans
        (signedSections_triangle (tenSections c g) _ _ _ (fun _ => rfl) (tenSections_negative c g)).symm))

theorem tenSections_at {T : Scheme.{u}} (c : Column) (g : T ⟶ Chart c) (j : Fin 10) :
    tenSections c g j =
      matrixMinors (Grassmannian.chartMatrix (k := 3) (n := 5) c (AffineSpace.toSpecMvPolyIntEquiv _ g)) j := by
  change Grassmannian.plucker _ ((Grassmannian.pluckerIndexEquiv 3 5).symm
    ((Grassmannian.pluckerIndexEquiv 3 5) (plus j))) = _
  exact congrArg (Grassmannian.plucker _)
    (Equiv.symm_apply_apply (Grassmannian.pluckerIndexEquiv 3 5) (plus j))

/-- A normalized solution, as actual functions on any scheme (including a nonreduced
scheme), gives a morphism into the original-field Grassmannian whose composite is its
specified polynomial-projective evaluation morphism. -/
theorem factors_normalized {k : Type u} [Field k] {T : Scheme.{u}}
    (κ : k →+* Γ(T, ⊤)) (p : Fin 10 → Γ(T, ⊤)) (t : Fin 10)
    (hp : p t = 1) (h : ∀ i, five p i = 0) :
    let hs : Ideal.span (Set.range p) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨t, rfl⟩) (by rw [hp]; exact isUnit_one)
    ∃ f : T ⟶ Grassmannian.schemeOverRing 3 5 (.of k),
      f ≫ immersion k = Proj.fromOfGlobalSections (polyGrading k 9) (eval₂Hom κ p)
        (map_irrelevant_eval₂Hom_eq_top κ p hs) := by
  intro hs
  let S := Spec (.of k)
  let coeff : T ⟶ S := T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom κ)
  let a : T ⟶ Chart (plus t) := (AffineSpace.toSpecMvPolyIntEquiv _).symm (pivotCoords p t)
  let b := a ≫ Grassmannian.chart 3 5 (plus t)
  let f : T ⟶ Grassmannian.schemeOverRing 3 5 (.of k) :=
    pullback.lift coeff b (terminal.hom_ext _ _)
  have ha : AffineSpace.toSpecMvPolyIntEquiv _ a = pivotCoords p t := Equiv.apply_symm_apply _ _
  have ha' : tenSections (plus t) a = p := by
    funext j
    rw [tenSections_at, ha, chartMatrix_recovered p t hp, normalized_minors p t hp h]
  have hb : b ≫ nine = toProjectiveSpaceAtUniverse p hs := by
    change (a ≫ Grassmannian.chart 3 5 (plus t)) ≫ _ = _
    rw [Category.assoc, chart_comp_nine, comp_chartNine]
    exact toProjectiveSpaceAtUniverse_congr ha' _ _
  refine ⟨f, hom_ext_polynomialModel ?_ ?_⟩
  · rw [Category.assoc, immersion_over, fromOfGlobalSections_comp_projToSpecCoeff κ p hs]
    change pullback.lift coeff b _ ≫ pullback.fst (terminal.from S)
      (terminal.from (Grassmannian.scheme.{u} 3 5)) = coeff
    exact pullback.lift_fst coeff b _
  · rw [Category.assoc, immersion, Category.assoc,
      polynomialComparison_iso_hom_comp_coordinateProjMap, nineOver_snd,
      ← Category.assoc, fromOfGlobalSections_comp_coordinateProjMap κ p hs]
    change (pullback.lift coeff b _ ≫ pullback.snd _ _) ≫ nine = _
    rw [pullback.lift_snd]
    exact hb

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

theorem form_on_chart {k : Type u} [Field k] (j : Fin 10)
    {d : ℕ} (F : polyGrading k 9 d) :
    let U : (AlgebraicGeometry.Proj (polyGrading k 9)).affineOpens :=
      ⟨Proj.basicOpen (polyGrading k 9) (X j), isAffineOpen_basicOpen_X (R := k) j⟩
    (formIdeal k d F).ideal U = Ideal.span {sectionsChartEquiv k j (dehomCoeff k j F.val)} := by
  intro U
  rw [← Scheme.IdealSheafData.ker_subschemeι (formIdeal k d F), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F _ (Scheme.IdealSheafData.ker_subschemeι _) j

/-- On a scheme mapping into the pivot chart the five equations vanish as actual functions
as soon as its kernel contains the five zero-scheme ideals. -/
theorem five_chartCoords {k : Type u} [Field k] {T : Scheme.{u}}
    (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (t : Fin 10)
    (hg : g ⁻¹ᵁ Proj.basicOpen (polyGrading k 9) (X t) = ⊤)
    (hker : pluckerIdeal k ≤ g.ker) (i : Fin 5) :
    five (Stacks.LinearSystemScheme.chartCoords g t hg) i = 0 := by
  let U : (AlgebraicGeometry.Proj (polyGrading k 9)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 9) (X t), isAffineOpen_basicOpen_X (R := k) t⟩
  let ev := (g.appLE U.1 ⊤ hg.ge).hom
  let e := sectionsChartEquiv k t
  let ρ := ev.comp (e.toRingHom.comp (dehomCoeff k t))
  have vars (v : Fin 10) : ρ (X v) = Stacks.LinearSystemScheme.chartCoords g t hg v := by
    change ev (sectionsChartEquiv k t (dehomCoeff k t (X v))) = _
    rw [sectionsChartEquiv_dehomCoeff k t 1 (X v) (by simpa using X_mem_degree_one k v)]
    rfl
  have heval : ρ (pluckerQuadrics k i).val =
      five (Stacks.LinearSystemScheme.chartCoords g t hg) i := by
    fin_cases i <;> simp [pluckerQuadrics, threeTermQuadric, five, vars]
  rw [← heval]
  let F := pluckerQuadrics k i
  have hle : formIdeal k 2 F ≤ g.ker := (le_iSup (fun i => formIdeal k 2 (pluckerQuadrics k i)) i).trans hker
  have hmem : e (dehomCoeff k t F.val) ∈ (formIdeal k 2 F).ideal U := by
    rw [form_on_chart]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz : (g.app U.1).hom (e (dehomCoeff k t F.val)) = 0 :=
    RingHom.mem_ker.mp <| g.ideal_ker_le U ((Scheme.IdealSheafData.le_def.mp hle) U hmem)
  change (T.presheaf.map (homOfLE hg.ge).op).hom ((g.app U.1).hom (e (dehomCoeff k t F.val))) = 0
  rw [hz, map_zero]

theorem factors_given_chart {k : Type u} [Field k] {T : Scheme.{u}}
    (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (t : Fin 10)
    (hg : g ⁻¹ᵁ Proj.basicOpen (polyGrading k 9) (X t) = ⊤) (hker : pluckerIdeal k ≤ g.ker) :
    ∃ f : T ⟶ Grassmannian.schemeOverRing 3 5 (.of k), f ≫ immersion k = g := by
  let s := g ≫ Stacks.LinearSystemScheme.projToSpec k 9
  let p := Stacks.LinearSystemScheme.chartCoords g t hg
  obtain ⟨f, hf⟩ := factors_normalized (Stacks.LinearSystemScheme.structRingHom k s) p t
    (Stacks.LinearSystemScheme.chartCoords_self g t hg) (five_chartCoords g t hg hker)
  exact ⟨f, hf.trans (Stacks.LinearSystemScheme.eq_coordMor_chartCoords s g rfl t hg).symm⟩

/-- The five-quadric subscheme is scheme-theoretically contained in the native Grassmannian
image, since its map on each pivot factors through the actual original-field immersion. -/
theorem image_kernel_le_pluckerIdeal (k : Type u) [Field k] :
    (immersion k).ker ≤ pluckerIdeal k := by
  let D := pluckerIdeal k
  let j := D.subschemeι
  let V := subschemeChart j
  let C := D.subscheme.openCoverOfIsOpenCover V (iSup_subschemeChart_eq_top j)
  change (immersion k).ker ≤ D
  rw [← Scheme.IdealSheafData.ker_subschemeι D, ← j.iInf_ker_openCover_map_comp C]
  apply le_iInf
  intro t
  let g := (V t).ι ≫ j
  have hg : g ⁻¹ᵁ Proj.basicOpen (polyGrading k 9) (X t) = ⊤ := by
    change (V t).ι ⁻¹ᵁ V t = ⊤
    simp
  have hker : D ≤ g.ker :=
    (Scheme.IdealSheafData.ker_subschemeι D).ge.trans ((V t).ι.le_ker_comp j)
  obtain ⟨f, hf⟩ := factors_given_chart g t hg hker
  change (immersion k).ker ≤ g.ker
  exact hf ▸ f.le_ker_comp (immersion k)

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff iSup_basicOpen_X_eq_top)
open Stacks.ProjectiveSpaceChartRatio
open Stacks.SectionsToProjectiveSpace
universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse Grassmannian.chartCover

private theorem coordinate_fraction_eval_zero {k : Type u} [Field k] {T : Scheme.{u}}
    (φ : MvPolynomial (Fin 10) k →+* Γ(T, ⊤))
    (hφ : (HomogeneousIdeal.irrelevant (polyGrading k 9)).toIdeal.map φ = ⊤)
    (t : Fin 10) (z : HomogeneousLocalization.Away (polyGrading k 9) (X t))
    (zero : Stacks.ProjGlobalSectionsAppTop.projAwayHom (polyGrading k 9) φ z = 0) :
    let G := polyGrading k 9
    let P := Proj.fromOfGlobalSections G φ hφ
    let h := Proj.fromOfGlobalSections_preimage_basicOpen G φ hφ Nat.one_pos (X_mem_degree_one k t)
    (P.appLE (Proj.basicOpen G (X t)) (T.basicOpen (φ (X t))) h.ge).hom
      ((Proj.awayToSection G (X t)).hom z) = 0 := by
  let U := T.basicOpen (φ (X t))
  have h := Stacks.LinearSystemScheme.awayToSection_comp_appLE_fromOfGlobalSections
    (𝒜 := polyGrading k 9) φ hφ Nat.one_pos (X_mem_degree_one k t)
  exact (congrArg (fun m : CommRingCat.of (HomogeneousLocalization.Away (polyGrading k 9) (X t)) ⟶
    Γ(T,U) => m.hom z) h).trans zero

/-- In a global coordinate presentation, a homogeneous polynomial that evaluates to zero
vanishes scheme-theoretically. On each target chart the pullback of its generator is the
restriction of zero times a power of the inverse of the pivot. -/
theorem formIdeal_le_ker_of_evaluation {k : Type u} [Field k] {T : Scheme.{u}}
    (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [QuasiCompact g]
    (φ : MvPolynomial (Fin 10) k →+* Γ(T, ⊤))
    (hφ : (HomogeneousIdeal.irrelevant (polyGrading k 9)).toIdeal.map φ = ⊤)
    (hg : g = Proj.fromOfGlobalSections (polyGrading k 9) φ hφ)
    {d : ℕ} (F : polyGrading k 9 d) (hz : φ F.val = 0) : formIdeal k d F ≤ g.ker := by
  let P := AlgebraicGeometry.Proj (polyGrading k 9)
  let U (t : Fin 10) : P.affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 9) (X t), isAffineOpen_basicOpen_X (R := k) t⟩
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U (Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top k 9)
  intro t
  rw [form_on_chart, Scheme.Hom.ker_apply]
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  apply RingHom.mem_ker.mpr
  let x := X (R := k) t
  have h1 : x ∈ polyGrading k 9 1 := X_mem_degree_one k t
  have hF : F.val ∈ polyGrading k 9 (d • 1) := by simpa using F.property
  let z := HomogeneousLocalization.Away.mk (polyGrading k 9) h1 d F.val hF
  have ht : g ⁻¹ᵁ (U t).1 = T.basicOpen (φ x) := by
    rw [hg]
    exact Proj.fromOfGlobalSections_preimage_basicOpen _ _ hφ Nat.one_pos h1
  have zzero : Stacks.ProjGlobalSectionsAppTop.projAwayHom (polyGrading k 9) φ z = 0 := by
    dsimp only [z]
    rw [Stacks.ProjGlobalSectionsAppTop.projAwayHom_apply_mk, hz, map_zero, zero_mul]
  have hlocal : (g.appLE (U t).1 (T.basicOpen (φ x)) ht.ge).hom
      ((Proj.awayToSection (polyGrading k 9) x).hom z) = 0 := by
    subst g
    exact coordinate_fraction_eval_zero φ hφ t z zzero
  rw [sectionsChartEquiv_dehomCoeff k t d F.val hF]
  change (g.app (U t).1).hom ((Proj.awayToSection (polyGrading k 9) x).hom z) = 0
  rw [Scheme.Hom.app_eq_appLE]
  calc
    _ = (T.presheaf.map (homOfLE ht.le).op).hom
          ((g.appLE (U t).1 (T.basicOpen (φ x)) ht.ge).hom
          ((Proj.awayToSection (polyGrading k 9) x).hom z)) :=
      (ConcreteCategory.congr_hom (g.appLE_map ht.ge (homOfLE ht.le).op)
        ((Proj.awayToSection (polyGrading k 9) x).hom z)).symm
    _ = 0 := by rw [hlocal, map_zero]

/-- The coordinate morphism of the native embedding after passage to any native chart
over the field and any further source change. -/
theorem immersion_on_chart {k : Type u} [Field k] {T : Scheme.{u}}
    (a : T ⟶ Grassmannian.schemeOverRing 3 5 (.of k)) (c : Column) (b : T ⟶ Chart c)
    (ha : a ≫ Grassmannian.schemeOver.toIntegral 3 5 (Spec (.of k)) =
      b ≫ Grassmannian.chart 3 5 c) :
    let κ := baseRingHom (a ≫ (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom)
    let p := tenSections c b
    a ≫ immersion k = Proj.fromOfGlobalSections (polyGrading k 9) (eval₂Hom κ p)
      (map_irrelevant_eval₂Hom_eq_top κ p (span_tenSections c b)) := by
  intro κ p
  apply hom_ext_polynomialModel
  · rw [Category.assoc, immersion_over,
      fromOfGlobalSections_comp_projToSpecCoeff κ p (span_tenSections c b)]
    exact (toSpecΓ_SpecMap_baseRingHom _).symm
  · rw [Category.assoc, immersion, Category.assoc,
      polynomialComparison_iso_hom_comp_coordinateProjMap, nineOver_snd, ← Category.assoc,
      ha, Category.assoc, chart_comp_nine, comp_chartNine,
      fromOfGlobalSections_comp_coordinateProjMap κ p (span_tenSections c b)]

theorem pluckerIdeal_le_image_kernel (k : Type u) [Field k] :
    pluckerIdeal k ≤ (immersion k).ker := by
  let S := Spec (.of k)
  let G := Grassmannian.schemeOver 3 5 S
  let α := Grassmannian.schemeOver.toIntegral 3 5 S
  let C := (Grassmannian.chartCover 3 5).pullback₁ α
  let j := immersion k
  let s := j ≫ projToSpecCoeff k 9
  letI : IsProper (projToSpecCoeff k 9) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 9
  letI : IsProper s := inferInstanceAs (IsProper (immersion k ≫ projToSpecCoeff k 9))
  letI : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian G := { __ := LocallyOfFiniteType.isLocallyNoetherian s }
  rw [← j.iInf_ker_openCover_map_comp C]
  apply le_iInf
  intro c
  let a := C.f c
  let T := C.X c
  let b : T ⟶ Chart c := pullback.snd α (Grassmannian.chart 3 5 c)
  letI : TopologicalSpace.NoetherianSpace T := (C.f c).isOpenEmbedding.isInducing.noetherianSpace
  let g := a ≫ j
  letI : QuasiCompact g := quasiCompact_of_noetherianSpace_source g
  let κ := baseRingHom (a ≫ (Grassmannian.schemeOver.over 3 5 S).hom)
  let p := tenSections c b
  let φ := eval₂Hom κ p
  have hφ := map_irrelevant_eval₂Hom_eq_top κ p (span_tenSections c b)
  have hg : g = Proj.fromOfGlobalSections (polyGrading k 9) φ hφ :=
    immersion_on_chart a c b pullback.condition
  have hfive (i : Fin 5) : five p i = 0 := by
    have hp : p = matrixMinors (Grassmannian.chartMatrix (k := 3) (n := 5) c
        (AffineSpace.toSpecMvPolyIntEquiv _ b)) := funext (tenSections_at c b)
    rw [hp]
    exact five_on_minors _ _
  apply iSup_le
  intro i
  apply formIdeal_le_ker_of_evaluation g φ hφ hg (pluckerQuadrics k i)
  have eval : φ (pluckerQuadrics k i).val = five p i := by
    fin_cases i <;> simp [φ, pluckerQuadrics, threeTermQuadric, five]
  exact eval.trans (hfive i)

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelB

theorem pluckerImmersion_kernel (k : Type u) [Field k] :
    (Plucker.immersion k).ker = pluckerIdeal k :=
  (Plucker.image_kernel_le_pluckerIdeal k).antisymm (Plucker.pluckerIdeal_le_image_kernel k)

/-- The native rank-two-quotient Grassmannian and the literal five-quadric subscheme
are isomorphic over the original field, with their two specified Plücker polarizations. -/
theorem polarizedPluckerModelStatement_proved : PolarizedPluckerModelStatement.{u} := by
  intro k _ _ _
  let D := pluckerIdeal k
  let j := Plucker.immersion k
  have h : D.subschemeι.ker = j.ker :=
    (Scheme.IdealSheafData.ker_subschemeι D).trans (pluckerImmersion_kernel k).symm
  let f := IsClosedImmersion.lift j D.subschemeι h.ge
  have hf : f ≫ j = D.subschemeι := IsClosedImmersion.lift_fac _ _ _
  letI : IsIso f := IsClosedImmersion.isIso_of_ker_eq D.subschemeι j f hf h
  refine ⟨asIso f, ?_, ?_⟩
  · change f ≫ (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom = _
    rw [← Plucker.immersion_over k, ← Category.assoc]
    exact congrArg (· ≫ projToSpecCoeff k 9) hf
  · exact ⟨(Scheme.Modules.pullback f).mapIso (Plucker.immersionPolarization k) ≪≫
      (Scheme.Modules.pullbackComp f j).app (twistingSheaf (polyGrading k 9) 1) ≪≫
      (Scheme.Modules.pullbackCongr hf).app _⟩

end FanoThreefolds.PanelB
end
