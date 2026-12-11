import FanoThreefolds.APIGenusEightConstructionUnit04
import FanoThreefolds.PanelBPluckerComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.SectionsToProjectiveSpace Stacks.ProjectiveSpaceChartRatio Stacks.ProjectiveChart
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

theorem factors_normalized {k : Type u} [Field k] {T : Scheme.{u}}
    (κ : k →+* Γ(T, ⊤)) (p : Fin 15 → Γ(T, ⊤)) (t : Fin 15)
    (hp : p t = 1) (h : ∀ i, fifteen p i = 0) :
    let hs : Ideal.span (Set.range p) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨t, rfl⟩) (by rw [hp]; exact isUnit_one)
    ∃ f : T ⟶ Grassmannian.schemeOverRing 4 6 (.of k),
      f ≫ immersion k = Proj.fromOfGlobalSections (polyGrading k 14) (eval₂Hom κ p)
        (map_irrelevant_eval₂Hom_eq_top κ p hs) := by
  intro hs
  let S := Spec (.of k)
  let coeff : T ⟶ S := T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom κ)
  let a : T ⟶ Chart (plus t) := (AffineSpace.toSpecMvPolyIntEquiv _).symm (pivotCoords p t)
  let b := a ≫ Grassmannian.chart 4 6 (plus t)
  let f : T ⟶ Grassmannian.schemeOverRing 4 6 (.of k) := pullback.lift coeff b (terminal.hom_ext _ _)
  have ha : AffineSpace.toSpecMvPolyIntEquiv _ a = pivotCoords p t := Equiv.apply_symm_apply _ _
  have ha' : sections (plus t) a = p := by
    funext j
    rw [sections_at, ha, chartMatrix_recovered p t hp, normalized_minors p t hp h]
  have hb : b ≫ fourteen = toProjectiveSpaceAtUniverse p hs := by
    change (a ≫ Grassmannian.chart 4 6 (plus t)) ≫ _ = _
    rw [Category.assoc, chart_comp_fourteen, comp_chartMap]
    exact toProjectiveSpaceAtUniverse_congr ha' _ _
  refine ⟨f, hom_ext_polynomialModel ?_ ?_⟩
  · rw [Category.assoc, immersion_over, fromOfGlobalSections_comp_projToSpecCoeff κ p hs]
    change pullback.lift coeff b _ ≫ pullback.fst (terminal.from S) (terminal.from (Grassmannian.scheme.{u} 4 6)) = coeff
    exact pullback.lift_fst coeff b _
  · rw [Category.assoc, immersion, Category.assoc, polynomialComparison_iso_hom_comp_coordinateProjMap,
      smallOver_snd, ← Category.assoc, fromOfGlobalSections_comp_coordinateProjMap κ p hs]
    change (pullback.lift coeff b _ ≫ pullback.snd _ _) ≫ fourteen = _
    rw [pullback.lift_snd]; exact hb

theorem form_on_chart {k : Type u} [Field k] (j : Fin 15) {d : ℕ} (F : polyGrading k 14 d) :
    let U : (AlgebraicGeometry.Proj (polyGrading k 14)).affineOpens :=
      ⟨Proj.basicOpen (polyGrading k 14) (X j), isAffineOpen_basicOpen_X (R := k) j⟩
    (formIdeal k d F).ideal U = Ideal.span {sectionsChartEquiv k j (dehomCoeff k j F.val)} := by
  intro U
  rw [← Scheme.IdealSheafData.ker_subschemeι (formIdeal k d F), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F _ (Scheme.IdealSheafData.ker_subschemeι _) j

theorem fifteen_chartCoords {k : Type u} [Field k] {T : Scheme.{u}}
    (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) (t : Fin 15)
    (hg : g ⁻¹ᵁ Proj.basicOpen (polyGrading k 14) (X t) = ⊤)
    (hker : grassmannIdeal k ≤ g.ker) (i : Fin 15) :
    fifteen (Stacks.LinearSystemScheme.chartCoords g t hg) i = 0 := by
  let U : (AlgebraicGeometry.Proj (polyGrading k 14)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 14) (X t), isAffineOpen_basicOpen_X (R := k) t⟩
  let ev := (g.appLE U.1 ⊤ hg.ge).hom
  let e := sectionsChartEquiv k t
  let ρ := ev.comp (e.toRingHom.comp (dehomCoeff k t))
  have vars : (fun v => ρ (X v)) = Stacks.LinearSystemScheme.chartCoords g t hg := by
    funext v
    change ev (sectionsChartEquiv k t (dehomCoeff k t (X v))) = _
    rw [sectionsChartEquiv_dehomCoeff k t 1 (X v) (by simpa using X_mem_degree_one k v)]; rfl
  rw [← vars, ← eval_quadric]
  let F := pluckerQuadrics k i
  have hle : formIdeal k 2 F ≤ g.ker := (le_iSup (fun i => formIdeal k 2 (pluckerQuadrics k i)) i).trans hker
  have hmem : e (dehomCoeff k t F.val) ∈ (formIdeal k 2 F).ideal U := by
    rw [form_on_chart]; exact Ideal.subset_span (Set.mem_singleton _)
  have hz : (g.app U.1).hom (e (dehomCoeff k t F.val)) = 0 :=
    RingHom.mem_ker.mp <| g.ideal_ker_le U ((Scheme.IdealSheafData.le_def.mp hle) U hmem)
  change (T.presheaf.map (homOfLE hg.ge).op).hom ((g.app U.1).hom (e (dehomCoeff k t F.val))) = 0
  rw [hz, map_zero]

theorem factors_given_chart {k : Type u} [Field k] {T : Scheme.{u}}
    (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) (t : Fin 15)
    (hg : g ⁻¹ᵁ Proj.basicOpen (polyGrading k 14) (X t) = ⊤) (hker : grassmannIdeal k ≤ g.ker) :
    ∃ f : T ⟶ Grassmannian.schemeOverRing 4 6 (.of k), f ≫ immersion k = g := by
  let s := g ≫ Stacks.LinearSystemScheme.projToSpec k 14
  let p := Stacks.LinearSystemScheme.chartCoords g t hg
  obtain ⟨f, hf⟩ := factors_normalized (Stacks.LinearSystemScheme.structRingHom k s) p t
    (Stacks.LinearSystemScheme.chartCoords_self g t hg) (fifteen_chartCoords g t hg hker)
  exact ⟨f, hf.trans (Stacks.LinearSystemScheme.eq_coordMor_chartCoords s g rfl t hg).symm⟩

theorem image_kernel_le_grassmannIdeal (k : Type u) [Field k] : (immersion k).ker ≤ grassmannIdeal k := by
  let D := grassmannIdeal k
  let j := D.subschemeι
  let V := subschemeChart j
  let C := D.subscheme.openCoverOfIsOpenCover V (iSup_subschemeChart_eq_top j)
  change (immersion k).ker ≤ D
  rw [← Scheme.IdealSheafData.ker_subschemeι D, ← j.iInf_ker_openCover_map_comp C]
  apply le_iInf
  intro t
  let g := (V t).ι ≫ j
  have hg : g ⁻¹ᵁ Proj.basicOpen (polyGrading k 14) (X t) = ⊤ := by change (V t).ι ⁻¹ᵁ V t = ⊤; simp
  have hker : D ≤ g.ker := (Scheme.IdealSheafData.ker_subschemeι D).ge.trans ((V t).ι.le_ker_comp j)
  obtain ⟨f, hf⟩ := factors_given_chart g t hg hker
  change (immersion k).ker ≤ g.ker
  exact hf ▸ f.le_ker_comp (immersion k)

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
