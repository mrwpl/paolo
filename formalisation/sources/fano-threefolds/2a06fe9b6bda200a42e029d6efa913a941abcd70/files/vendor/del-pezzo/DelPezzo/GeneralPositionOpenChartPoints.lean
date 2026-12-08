import DelPezzo.GeneralPositionOpenChartData

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial

universe u
namespace DelPezzo.PlaneConfiguration
noncomputable section
variable (k : Type u) [Field k]

/-- Evaluation in the standard chart of a rational point fixes the given ground field. -/
theorem chartEval_C (q : Point k) (i : Fin 3) (h : value k q ∈ pivotOpen k i) (r : k) :
    chartEval k q i h (C r) = r := by
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  let U := pivotOpen k i
  have hw : q.left ≫ (plane k).hom = 𝟙 (base k) := Over.w q
  have comp : (plane k).hom.appLE ⊤ U le_top ≫ q.left.appLE U ⊤ (point_range_le k q i h) =
      𝟙 Γ(base k, ⊤) := by
    have hc := Scheme.Hom.appLE_comp_appLE q.left (plane k).hom ⊤ U ⊤
      (show U ≤ (plane k).hom ⁻¹ᵁ ⊤ from le_top) (point_range_le k q i h)
    have he := (Scheme.Hom.app_eq_appLE (q.left ≫ (plane k).hom) (U := ⊤)).symm
    exact hc.trans (he.trans ((congrArg (fun g : base k ⟶ base k => g.appTop) hw).trans
      Scheme.Hom.id_appTop))
  change e.hom (q.left.appLE U ⊤ _ (Stacks.ProjectiveChart.sectionsChartEquiv k i (C r))) = r
  rw [Stacks.ProjectiveChart.sectionsChartEquiv_C]
  have hc := congrArg (fun f : Γ(base k, ⊤) ⟶ Γ(base k, ⊤) => f (e.inv r)) comp
  exact (congrArg (fun z => e.hom z) hc).trans (e.inv_hom_id_apply r)

/-- All polynomial values at the marked point are ordinary affine evaluation. -/
theorem chartEval_eq_eval (q : Point k) (i : Fin 3) (h : value k q ∈ pivotOpen k i) :
    chartEval k q i h = eval (chartCoords k q i h) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [chartEval_C, eval_C]
  · intro j
    rw [eval_X]
    rfl

/-- The original scheme point in the chart has precisely the affine evaluation kernel. -/
theorem chartPrime_asIdeal (q : Point k) (i : Fin 3) (h : value k q ∈ pivotOpen k i) :
    ((pivotAffine k i).primeIdealOf ⟨value k q, h⟩).asIdeal =
      RingHom.ker ((eval (chartCoords k q i h)).comp
        (Stacks.ProjectiveChart.sectionsChartEquiv k i).symm.toRingHom) := by
  let x := IsLocalRing.closedPoint k
  let V := isAffineOpen_top (base k)
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  let c := Stacks.ProjectiveChart.sectionsChartEquiv k i
  have source : V.primeIdealOf ⟨x, trivial⟩ = PrimeSpectrum.comap e.hom.hom x := by
    apply PrimeSpectrum.comap_injective_of_surjective e.inv.hom
      ((ConcreteCategory.isIso_iff_bijective e.inv).mp inferInstance).surjective
    exact Subsingleton.elim _ _
  have comp := IsAffineOpen.comap_primeIdealOf_appLE (f := q.left) (pivotOpen k i)
    (pivotAffine k i) ⊤ V (point_range_le k q i h) (show x ∈ (⊤ : (base k).Opens) from trivial)
  have factor : (pivotAffine k i).primeIdealOf ⟨value k q, h⟩ =
      PrimeSpectrum.comap (q.left.appLE (pivotOpen k i) ⊤ (point_range_le k q i h)).hom
        (PrimeSpectrum.comap e.hom.hom x) := comp.symm.trans
          (congrArg (PrimeSpectrum.comap (q.left.appLE (pivotOpen k i) ⊤
            (point_range_le k q i h)).hom) source)
  ext a
  rw [factor, ← chartEval_eq_eval k q i h]
  change e.hom (q.left.appLE (pivotOpen k i) ⊤ _ a) ∈ IsLocalRing.maximalIdeal k ↔
    e.hom (q.left.appLE (pivotOpen k i) ⊤ _ (c (c.symm a))) = 0
  rw [c.apply_symm_apply, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

/-- Every prescribed affine coordinate pair gives an actual over-field point in this chart. -/
theorem exists_point_with_chartCoords (i : Fin 3) (a : Fin 2 → k) :
    ∃ (q : Point k) (h : value k q ∈ pivotOpen k i), chartCoords k q i h = a := by
  let U := pivotOpen k i
  let hU : IsAffineOpen U := pivotAffine k i
  let R : CommRingCat.{u} := Γ((plane k).left, U)
  let c : MvPolynomial (Fin 2) k ≃+* R := Stacks.ProjectiveChart.sectionsChartEquiv k i
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  let f : R ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (R := R) (S := k) ((eval a).comp c.symm.toRingHom)
  let m := Spec.map f ≫ hU.fromSpec
  let s := (plane k).hom
  have coeff : e.inv ≫ s.appLE ⊤ U le_top ≫ f = 𝟙 _ := by
    ext r
    change eval a (c.symm (s.appLE ⊤ U le_top (e.inv r))) = r
    have constant : c (C r) = s.appLE ⊤ U le_top (e.inv r) :=
      Stacks.ProjectiveChart.sectionsChartEquiv_C k i r
    exact (congrArg (fun z : R => eval a (c.symm z)) constant.symm).trans
      ((congrArg (eval a) (c.symm_apply_apply (C r))).trans (MvPolynomial.eval_C _))
  have overBase : m ≫ s = 𝟙 (base k) := by
    calc
      m ≫ s = Spec.map f ≫ Spec.map (s.appLE ⊤ U le_top) ≫ Spec.map e.inv := by
        rw [← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
          IsAffineOpen.SpecMap_appLE_fromSpec s (isAffineOpen_top (base k)) hU le_top]
        exact Category.assoc ..
      _ = Spec.map (e.inv ≫ s.appLE ⊤ U le_top ≫ f) := by
        simp only [Spec.map_comp, Category.assoc]
      _ = 𝟙 _ := by rw [coeff, Spec.map_id]
  let q : Point k := Over.homMk m overBase
  let x := IsLocalRing.closedPoint k
  have h : value k q ∈ U := by
    exact (Set.ext_iff.mp hU.range_fromSpec (value k q)).mp ⟨Spec.map f x, rfl⟩
  refine ⟨q, h, ?_⟩
  have prime : hU.primeIdealOf ⟨value k q, h⟩ = Spec.map f x :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨value k q, h⟩)
  funext j
  let F : MvPolynomial (Fin 2) k := X j - C (a j)
  have mem : c F ∈ (Spec.map f x).asIdeal := by
    change eval a (c.symm (c F)) ∈ IsLocalRing.maximalIdeal k
    simp [F, IsLocalRing.maximalIdeal_eq_bot]
  have identify := (congrArg (fun z : PrimeSpectrum R => z.asIdeal) prime.symm).trans
    (chartPrime_asIdeal k q i h)
  rw [identify] at mem
  change eval (chartCoords k q i h) (c.symm (c F)) = 0 at mem
  simpa [F, sub_eq_zero] using mem

end
end DelPezzo.PlaneConfiguration
