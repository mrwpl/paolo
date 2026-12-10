import FanoThreefolds.APIGenusEightConstructionUnit05

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpaceChartRatio Stacks.SectionsToProjectiveSpace Stacks.ProjectiveChart
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse Grassmannian.chartCover

private theorem coordinate_fraction_eval_zero {k : Type u} [Field k] {T : Scheme.{u}}
    (φ : MvPolynomial (Fin 15) k →+* Γ(T, ⊤))
    (hφ : (HomogeneousIdeal.irrelevant (polyGrading k 14)).toIdeal.map φ = ⊤)
    (t : Fin 15) (z : HomogeneousLocalization.Away (polyGrading k 14) (X t))
    (zero : Stacks.ProjGlobalSectionsAppTop.projAwayHom (polyGrading k 14) φ z = 0) :
    let G := polyGrading k 14
    let P := Proj.fromOfGlobalSections G φ hφ
    let h := Proj.fromOfGlobalSections_preimage_basicOpen G φ hφ Nat.one_pos (X_mem_degree_one k t)
    (P.appLE (Proj.basicOpen G (X t)) (T.basicOpen (φ (X t))) h.ge).hom ((Proj.awayToSection G (X t)).hom z) = 0 := by
  let U := T.basicOpen (φ (X t))
  have h := Stacks.LinearSystemScheme.awayToSection_comp_appLE_fromOfGlobalSections
    (𝒜 := polyGrading k 14) φ hφ Nat.one_pos (X_mem_degree_one k t)
  exact (congrArg (fun m : CommRingCat.of (HomogeneousLocalization.Away (polyGrading k 14) (X t)) ⟶
    Γ(T,U) => m.hom z) h).trans zero

theorem formIdeal_le_ker_of_evaluation {k : Type u} [Field k] {T : Scheme.{u}}
    (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) [QuasiCompact g]
    (φ : MvPolynomial (Fin 15) k →+* Γ(T, ⊤)) (hφ : (HomogeneousIdeal.irrelevant (polyGrading k 14)).toIdeal.map φ = ⊤)
    (hg : g = Proj.fromOfGlobalSections (polyGrading k 14) φ hφ) {d : ℕ} (F : polyGrading k 14 d)
    (hz : φ F.val = 0) : formIdeal k d F ≤ g.ker := by
  let P := AlgebraicGeometry.Proj (polyGrading k 14)
  let U (t : Fin 15) : P.affineOpens := ⟨Proj.basicOpen (polyGrading k 14) (X t), isAffineOpen_basicOpen_X (R := k) t⟩
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U (Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top k 14)
  intro t
  rw [form_on_chart, Scheme.Hom.ker_apply]
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  apply RingHom.mem_ker.mpr
  let x := X (R := k) t
  have h1 : x ∈ polyGrading k 14 1 := X_mem_degree_one k t
  have hF : F.val ∈ polyGrading k 14 (d • 1) := by simpa using F.property
  let z := HomogeneousLocalization.Away.mk (polyGrading k 14) h1 d F.val hF
  have ht : g ⁻¹ᵁ (U t).1 = T.basicOpen (φ x) := by
    rw [hg]; exact Proj.fromOfGlobalSections_preimage_basicOpen _ _ hφ Nat.one_pos h1
  have zzero : Stacks.ProjGlobalSectionsAppTop.projAwayHom (polyGrading k 14) φ z = 0 := by
    dsimp only [z]; rw [Stacks.ProjGlobalSectionsAppTop.projAwayHom_apply_mk, hz, map_zero, zero_mul]
  have hlocal : (g.appLE (U t).1 (T.basicOpen (φ x)) ht.ge).hom ((Proj.awayToSection (polyGrading k 14) x).hom z) = 0 := by
    subst g; exact coordinate_fraction_eval_zero φ hφ t z zzero
  rw [sectionsChartEquiv_dehomCoeff k t d F.val hF]
  change (g.app (U t).1).hom ((Proj.awayToSection (polyGrading k 14) x).hom z) = 0
  rw [Scheme.Hom.app_eq_appLE]
  calc
    _ = (T.presheaf.map (homOfLE ht.le).op).hom ((g.appLE (U t).1 (T.basicOpen (φ x)) ht.ge).hom
          ((Proj.awayToSection (polyGrading k 14) x).hom z)) :=
      (ConcreteCategory.congr_hom (g.appLE_map ht.ge (homOfLE ht.le).op) ((Proj.awayToSection (polyGrading k 14) x).hom z)).symm
    _ = 0 := by rw [hlocal, map_zero]

theorem immersion_on_chart {k : Type u} [Field k] {T : Scheme.{u}}
    (a : T ⟶ Grassmannian.schemeOverRing 4 6 (.of k)) (c : Column) (b : T ⟶ Chart c)
    (ha : a ≫ Grassmannian.schemeOver.toIntegral 4 6 (Spec (.of k)) = b ≫ Grassmannian.chart 4 6 c) :
    let κ := baseRingHom (a ≫ (Grassmannian.schemeOver.over 4 6 (Spec (.of k))).hom)
    let p := sections c b
    a ≫ immersion k = Proj.fromOfGlobalSections (polyGrading k 14) (eval₂Hom κ p)
      (map_irrelevant_eval₂Hom_eq_top κ p (span_sections c b)) := by
  intro κ p
  apply hom_ext_polynomialModel
  · rw [Category.assoc, immersion_over, fromOfGlobalSections_comp_projToSpecCoeff κ p (span_sections c b)]
    exact (toSpecΓ_SpecMap_baseRingHom _).symm
  · rw [Category.assoc, immersion, Category.assoc, polynomialComparison_iso_hom_comp_coordinateProjMap,
      smallOver_snd, ← Category.assoc, ha, Category.assoc, chart_comp_fourteen, comp_chartMap,
      fromOfGlobalSections_comp_coordinateProjMap κ p (span_sections c b)]

theorem grassmannIdeal_le_image_kernel (k : Type u) [Field k] : grassmannIdeal k ≤ (immersion k).ker := by
  let S := Spec (.of k)
  let G := Grassmannian.schemeOver 4 6 S
  let α := Grassmannian.schemeOver.toIntegral 4 6 S
  let C := (Grassmannian.chartCover 4 6).pullback₁ α
  let j := immersion k
  let s := j ≫ projToSpecCoeff k 14
  letI : IsProper (projToSpecCoeff k 14) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 14
  letI : IsProper s := inferInstanceAs (IsProper (immersion k ≫ projToSpecCoeff k 14))
  letI : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian G := { __ := LocallyOfFiniteType.isLocallyNoetherian s }
  rw [← j.iInf_ker_openCover_map_comp C]
  apply le_iInf
  intro c
  let a := C.f c
  let T := C.X c
  let b : T ⟶ Chart c := pullback.snd α (Grassmannian.chart 4 6 c)
  letI : TopologicalSpace.NoetherianSpace T := (C.f c).isOpenEmbedding.isInducing.noetherianSpace
  let g := a ≫ j
  letI : QuasiCompact g := quasiCompact_of_noetherianSpace_source g
  let κ := baseRingHom (a ≫ (Grassmannian.schemeOver.over 4 6 S).hom)
  let p := sections c b
  let φ := eval₂Hom κ p
  have hφ := map_irrelevant_eval₂Hom_eq_top κ p (span_sections c b)
  have hg : g = Proj.fromOfGlobalSections (polyGrading k 14) φ hφ := immersion_on_chart a c b pullback.condition
  apply iSup_le
  intro i
  apply formIdeal_le_ker_of_evaluation g φ hφ hg (pluckerQuadrics k i)
  rw [eval_quadric]
  have hp : (fun j => φ (X j)) = p := funext (fun _ => eval₂Hom_X' _ _ _)
  rw [hp, show p = matrixMinors _ from funext (sections_at c b)]
  exact fifteen_on_minors _ _

theorem immersion_kernel (k : Type u) [Field k] : (immersion k).ker = grassmannIdeal k :=
  le_antisymm (image_kernel_le_grassmannIdeal k) (grassmannIdeal_le_image_kernel k)

noncomputable def modelIso (k : Type u) [Field k] : (grassmannIdeal k).subscheme ≅ Grassmannian.schemeOverRing 4 6 (.of k) := by
  let D := grassmannIdeal k
  let j := immersion k
  have h : D.subschemeι.ker = j.ker := (Scheme.IdealSheafData.ker_subschemeι D).trans (immersion_kernel k).symm
  let f := IsClosedImmersion.lift j D.subschemeι h.ge
  letI : IsIso f := IsClosedImmersion.isIso_lift j D.subschemeι h.symm
  exact asIso f

theorem modelIso_fac (k : Type u) [Field k] : (modelIso k).hom ≫ immersion k = (grassmannIdeal k).subschemeι :=
  IsClosedImmersion.lift_fac _ _ _

theorem modelIso_over (k : Type u) [Field k] : (modelIso k).hom ≫ (Grassmannian.schemeOver.over 4 6 (Spec (.of k))).hom =
    (grassmannIdeal k).subschemeι ≫ projToSpecCoeff k 14 := by rw [← immersion_over, ← Category.assoc, modelIso_fac]

noncomputable def modelIso_twist (k : Type u) [Field k] (n : ℤ) : (Scheme.Modules.pullback (modelIso k).hom).obj (nativeTwist k n) ≅
    sectionTwist (grassmannIdeal k).subschemeι n :=
  (Scheme.Modules.pullback (modelIso k).hom).mapIso (immersionTwistIso k n) ≪≫
    (Scheme.Modules.pullbackComp (modelIso k).hom (immersion k)).app _ ≪≫ (Scheme.Modules.pullbackCongr (modelIso_fac k)).app _

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
