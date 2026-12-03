import FanoThreefolds.QuadricsRegularCurve
import FanoThreefolds.GenerationMembers
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.PlaneConic
import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Sections
import StacksFrontier.AlgebraicGeometry.FormalGeometry.ComparisonShortExact
import FanoThreefolds.PanelBAmbientAlgebra
import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.PullbackUniverse
import FanoThreefolds.PanelBDegreeFiveEmbedding

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.AlgebraicGeometry.ProjPolyChart

universe u
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible

/-- A generated line bundle has a regular section on a proper scheme over an
infinite field. This avoids all associated points, including embedded ones. -/
theorem ellipticCut_exists_regular_section {k : Type u} [Field k] [Infinite k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f]
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (gen : GeneratesStalks (fun t : Γ(L, ⊤) => t)) :
    ∃ a : L.sections, IsRegularSection C.sheaf.obj C.ringCatSheaf.property a := by
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian C := ⟨⟩
  obtain ⟨a, ha⟩ := exists_section_detecting_fixed_points f L
    (Stacks.Divisors.schemeAssociatedPoints C) (Stacks.Divisors.finite_schemeAssociatedPoints C)
  refine ⟨Stacks.SheafOfModules.sectionsOfTop L a,
    (Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul L _).2 ?_⟩
  intro x hx
  have evaluate := congrArg (fun v : Γ(L, ⊤) => L.presheaf.Γgerm x v)
    (Stacks.SheafOfModules.sectionsOfTop_eval_top L a)
  obtain ⟨b, hb⟩ := exists_mem_nvCover_of_generatesStalks (fun z : Γ(L, ⊤) => z) gen x
  exact fun h => ((Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff C L b x).mp hb) ((ha x hx).mp (evaluate ▸ h) b)

private theorem elliptic_finite_points {k : Type u} [Field k] {Z : Scheme.{u}}
    (q : Z ⟶ Spec (.of k)) [IsFinite q] : Finite Z := by
  letI : Finite (Spec (.of k)) := inferInstanceAs (Finite (PrimeSpectrum k))
  exact Finite.of_finite_univ (by
    simpa only [Set.preimage_univ] using
      (q.finite_preimage (Set.finite_univ : (Set.univ : Set (Spec (.of k))).Finite)))

/-- A second section avoids the entire finite zero scheme of a prescribed
regular section on a proper curve. Neither the curve nor its hyperplane
section needs to be reduced. -/
theorem ellipticCut_exists_covering_section {k : Type u} [Field k] [Infinite k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f]
    (hd : topologicalKrullDim C ≤ 1) (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (gen : GeneratesStalks (fun t : Γ(L, ⊤) => t))
    (t : L.sections) (ht : IsRegularSection C.sheaf.obj C.ringCatSheaf.property t) :
    ∃ b : Γ(L, ⊤), nvOpen L (t.eval (op ⊤)) ⊔ nvOpen L b = ⊤ := by
  let a := t.eval (op ⊤)
  let D := zeroScheme C L a
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection C L t).2 ht
  let q := D.subschemeι ≫ f
  letI : IsFinite q := isFinite_divisorSubscheme k f hd D
  letI : Finite D.subscheme := elliptic_finite_points q
  obtain ⟨b, hb⟩ := exists_section_detecting_fixed_points f L (Set.range D.subschemeι)
    (Set.finite_range _)
  refine ⟨b, eq_top_iff.mpr fun x _ => ?_⟩
  by_cases hx : x ∈ nvOpen L a
  · exact Or.inl hx
  · apply Or.inr
    apply (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff C L b x).mpr
    intro hz
    have supp : x ∈ D.supportSet := Classical.not_not.mp (fun hn =>
      hx ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L a x).mpr hn))
    have xs : x ∈ Set.range D.subschemeι := by rw [D.range_subschemeι]; exact supp
    obtain ⟨c, hc⟩ := exists_mem_nvCover_of_generatesStalks (fun z : Γ(L, ⊤) => z) gen x
    exact ((Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff C L c x).mp hc) ((hb x xs).mp hz c)

/-- For an embedded linear system the actual ratios of its coordinate
sections generate the ring of every standard affine chart over k. -/
theorem ellipticCut_adjoin_chart_ratios {k : Type u} [Field k] {C : Scheme.{u}}
    {L : C.Modules} [Stacks.Ample.IsInvertibleModule C L] {n : ℕ}
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (f : C ⟶ Spec (.of k)) [IsClosedImmersion (toPolynomialModel s hs f)]
    (i : Fin (n + 1)) :
    letI := (chartBaseHom s f i).toAlgebra
    Algebra.adjoin k (Set.range (ratio s i)) = ⊤ := by
  letI := (chartBaseHom s f i).toAlgebra
  let j := toPolynomialModel s hs f
  let V := Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)
  have e : nvCover s i ≤ j ⁻¹ᵁ V := nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i
  have pre : j ⁻¹ᵁ V = nvCover s i := PlaneConic.preimage_basicOpen_toPolynomialModel s hs f i
  have hV : IsAffineOpen V := Proj.isAffineOpen_basicOpen _ _ (X_mem_one k n i) Nat.one_pos
  have sur : Function.Surjective (j.appLE V (nvCover s i) e) :=
    (PlaneConic.bijective_presheaf_map_of_eq pre.symm (homOfLE e).op).2.comp (j.app_surjective V hV)
  let chart := (chartEquiv k n i).trans
    (Proj.basicOpenIsoAway _ _ (X_mem_one k n i) Nat.one_pos).commRingCatIsoToRingEquiv
  have poly : Function.Surjective (chartPullback s hs f i) := sur.comp chart.surjective
  let y := fun t : {j : Fin (n+1) // j ≠ i} => ratio s i t.val
  have onto : Function.Surjective (MvPolynomial.aeval (R := k) y) := by
    rw [chartPullback_eq] at poly
    exact poly
  apply top_unique
  calc
    (⊤ : Subalgebra k Γ(C, nvCover s i)) = (MvPolynomial.aeval (R := k) y).range :=
      ((AlgHom.range_eq_top _).mpr onto).symm
    _ = Algebra.adjoin k (Set.range y) := MvPolynomial.aeval_range (R := k) y
    _ ≤ Algebra.adjoin k (Set.range (ratio s i)) :=
      Algebra.adjoin_mono (fun _ ⟨z, hz⟩ => ⟨z.val, hz⟩)

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Opposite
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance panelBQuadraticMonoidal (C : Scheme.{u}) :
    MonoidalCategory C.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal C.sheaf.obj C.ringCatSheaf.property

/-- The actual pure tensor of two sections of the same line bundle. -/
noncomputable abbrev polarizationProduct {Y : Scheme.{u}} (L : Y.Modules)
    (a b : Γ(L, ⊤)) : Γ(L ⊗ L, ⊤) :=
  Stacks.SheafOfModules.tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property (op ⊤) L L a b

/-- The span of products of a possibly incomplete system inside the sections
of its actual tensor-square sheaf. -/
noncomputable def quadraticSectionSpan {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (L : Y.Modules) (U : Submodule k (globalSectionsOverField k f L)) :
    Submodule k (globalSectionsOverField k f (L ⊗ L)) :=
  Submodule.span k {z | ∃ a ∈ U, ∃ b ∈ U, polarizationProduct L a b = z}

theorem polarizationProduct_mem {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (L : Y.Modules) (U : Submodule k (globalSectionsOverField k f L))
    {a b : globalSectionsOverField k f L} (ha : a ∈ U) (hb : b ∈ U) :
    polarizationProduct L a b ∈ quadraticSectionSpan f L U :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- Pullback of a product in the section spelling used by the complete linear system. -/
theorem polarizationProduct_pullbackSectionTop {Z Y : Scheme.{u}} (i : Z ⟶ Y) (L : Y.Modules)
    (v w : Γ(L, ⊤)) :
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i L L).hom.val.app (op ⊤)
      (pullbackSectionTop i (L ⊗ L) (polarizationProduct L v w)) =
        polarizationProduct ((Scheme.Modules.pullback i).obj L)
          (pullbackSectionTop i L v) (pullbackSectionTop i L w) := by
  let M := (Scheme.Modules.pullback i).obj L
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i L L
  have transport := congrArg (fun a : Γ((Scheme.Modules.pullback i).obj (L ⊗ L), ⊤) =>
    c.hom.val.app (op ⊤) a) (pullbackGlobalSections_eq_pullbackSectionTop i (L ⊗ L)
      (polarizationProduct L v w)).symm
  exact transport.trans ((Stacks.PullbackTensorIso.pullbackGlobalSections_tensorSectionsAt i L L v w).trans
    (congrArg₂ (polarizationProduct M) (pullbackGlobalSections_eq_pullbackSectionTop i L v)
      (pullbackGlobalSections_eq_pullbackSectionTop i L w)))

theorem polarizationProduct_section_arrow {Y : Scheme.{u}} (L : Y.Modules)
    (t : L.sections) (v : Γ(L, ⊤)) :
    (((ρ_ L).inv ≫ L ◁ L.unitHomEquiv.symm t).val.app (op ⊤)) v =
      polarizationProduct L v (t.eval (op ⊤)) := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let u : Γ(O, ⊤) := (1 : Γ(Y, ⊤))
  let q := Stacks.SheafOfModules.tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property
    (op ⊤) L O v u
  have qr : (ρ_ L).hom.val.app (op ⊤) q = v :=
    Stacks.SheafOfModules.tensorSections_rightUnitorAt Y.sheaf.obj Y.ringCatSheaf.property
      (op ⊤) L v
  have hq : (ρ_ L).inv.val.app (op ⊤) v = q :=
    (congrArg (fun z : Γ(L, ⊤) => (ρ_ L).inv.val.app (op ⊤) z) qr.symm).trans
      (congrArg (fun m : L ⊗ O ⟶ L ⊗ O => m.val.app (op ⊤) q) (ρ_ L).hom_inv_id)
  have ht : (L.unitHomEquiv.symm t).val.app (op ⊤) u = t.eval (op ⊤) := by
    rw [show (L.unitHomEquiv.symm t).val.app (op ⊤) u =
      (1 : Γ(Y, ⊤)) • L.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op
        (t.eval (op ⊤)) from Scheme.Modules.unitHomEquiv_symm_app_apply L t ⊤ 1, one_smul]
    exact L.presheaf.map_id_apply _ _
  change (L ◁ L.unitHomEquiv.symm t).val.app (op ⊤)
    ((ρ_ L).inv.val.app (op ⊤) v) = _
  rw [hq]
  refine (congrArg (fun m : L ⊗ O ⟶ L ⊗ L => m.val.app (op ⊤) q)
    (MonoidalCategory.id_tensorHom L (L.unitHomEquiv.symm t)).symm).trans ?_
  exact (Stacks.SheafOfModules.tensorSections_tensorMapAt Y.sheaf.obj
    Y.ringCatSheaf.property (op ⊤) L L O L (𝟙 L) (L.unitHomEquiv.symm t) v u).trans
      (congrArg (polarizationProduct L v) ht)

private noncomputable def squareRestriction {k : Type u} [Field k] {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (L : Y.Modules) (i : Z ⟶ Y) :
    globalSectionsOverField k f (L ⊗ L) →ₗ[k]
      globalSectionsOverField k (i ≫ f) ((Scheme.Modules.pullback i).obj L ⊗ (Scheme.Modules.pullback i).obj L) :=
  (globalSectionsOverFieldMap k (i ≫ f)
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i L L).hom).hom.comp
      (recognitionRestriction f (L ⊗ L) i)

private theorem quadraticSpan_le_map {k : Type u} [Field k] {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (L : Y.Modules) (i : Z ⟶ Y) :
    quadraticSectionSpan (i ≫ f) ((Scheme.Modules.pullback i).obj L) (recognitionRestriction f L i).range ≤
      (quadraticSectionSpan f L ⊤).map (squareRestriction f L i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨v,rfl⟩, _, ⟨w,rfl⟩, rfl⟩
  exact ⟨_, polarizationProduct_mem f L ⊤ (a := v) (b := w) trivial trivial,
    polarizationProduct_pullbackSectionTop i L (show Γ(L, ⊤) from v) (show Γ(L, ⊤) from w)⟩

private theorem squareRestriction_ker {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (t : L.sections) (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t) :
    (squareRestriction f L (zeroScheme Y L (t.eval (op ⊤))).subschemeι).ker ≤ quadraticSectionSpan f L ⊤ := by
  let i := (zeroScheme Y L (t.eval (op ⊤))).subschemeι
  let cmp := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i L L
  intro z hz
  have raw : pullbackSectionTop i (L ⊗ L) z = 0 := by
    apply Scheme.Modules.hom_app_injective cmp (op ⊤)
    exact (show squareRestriction f L i z = 0 from hz).trans ((cmp.hom.val.app (op ⊤)).hom.map_zero).symm
  obtain ⟨w, seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection Y L t reg L
  have unit : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (L ⊗ L)).app ⊤ z = 0 := raw
  obtain ⟨v, hv⟩ := Stacks.Algebraization.exists_app_eq_of_shortExact _ seq ⊤ z unit
  have eq : polarizationProduct L v (t.eval (op ⊤)) = z := (polarizationProduct_section_arrow L t v).symm.trans hv
  exact eq ▸ polarizationProduct_mem f L ⊤ (a := v) (b := t.eval (op ⊤)) trivial trivial

private theorem top_of_full_subspace_image {k V W : Type u} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (Q : Submodule k V) (U : Submodule k W)
    (ker : f.ker ≤ Q) (mapped : U ≤ Q.map f) (full : U = ⊤) : Q = ⊤ := by
  have surj : Q.map f = ⊤ := top_unique (full.ge.trans mapped)
  exact (Submodule.comap_map_eq_self ker).symm.trans
    ((congrArg (Submodule.comap f) surj).trans (Submodule.comap_top f))

/-- Quadratic generation lifts across a regular hyperplane member when the
restricted linear system generates its quadratic sections. -/
theorem quadraticSectionSpan_of_regular_cut {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (t : L.sections) (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t) :
    let i := (zeroScheme Y L (t.eval (op ⊤))).subschemeι
    let M := (Scheme.Modules.pullback i).obj L
    quadraticSectionSpan (i ≫ f) M (LinearMap.range (recognitionRestriction f L i)) = ⊤ →
      quadraticSectionSpan f L ⊤ = ⊤ := by
  intro i M down
  exact top_of_full_subspace_image (squareRestriction f L i) (quadraticSectionSpan f L ⊤)
    (quadraticSectionSpan (i ≫ f) M (recognitionRestriction f L i).range)
    (squareRestriction_ker f L t reg) (quadraticSpan_le_map f L i) down

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Opposite
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open scoped Pointwise
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance ellipticFiniteMonoidal (C : Scheme.{u}) :
    MonoidalCategory C.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal C.sheaf.obj C.ringCatSheaf.property

noncomputable abbrev ellipticGroundHom {k : Type u} [Field k] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of k)) : k →+* Γ(Z, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom

/-- Multiples of a section by actual global regular functions, as a linear
map for the structure morphism's k-action on both spaces. -/
noncomputable def ellipticFrameMap {k : Type u} [Field k] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of k)) (M : Z.Modules) (b : Γ(M, ⊤)) :
    letI := (ellipticGroundHom f).toAlgebra
    Γ(Z, ⊤) →ₗ[k] globalSectionsOverField k f M := by
  letI := (ellipticGroundHom f).toAlgebra
  exact {
    toFun := fun a : Γ(Z, ⊤) => a • b
    map_add' := fun x y => add_smul x y b
    map_smul' := fun r x => mul_smul (ellipticGroundHom f r) x b }

private theorem resT_top {Z : Scheme.{u}} (M : Z.Modules) (x : Γ(M, ⊤)) :
    resT (⊤ : Z.Opens) x = x := M.presheaf.map_id_apply _ _

theorem ellipticFrameMap_bijective {k : Type u} [Field k] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of k)) (M : Z.Modules) [Stacks.Ample.IsInvertibleModule Z M]
    (b : Γ(M, ⊤)) (hb : nvOpen M b = ⊤) :
    Function.Bijective (ellipticFrameMap f M b) := by
  have bij := Stacks.NonvanishingSpelling.bijective_smul Z M b hb.ge
  change Function.Bijective (fun a : Γ(Z, ⊤) => a • resT (⊤ : Z.Opens) b) at bij
  rw [resT_top] at bij
  exact bij

/-- In a single affine chart of an embedded scheme, any subsystem of
codimension one containing all of its embedding coordinates spans every
quadratic section. The target uses the supplied line bundle and includes
nilpotent functions when the scheme is nonreduced. -/
theorem quadraticSectionSpan_of_framed_closed_chart {k : Type u} [Field k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (M : Z.Modules)
    [Stacks.Ample.IsInvertibleModule Z M] [FiniteDimensional k (globalSectionsOverField k f M)]
    (U : Submodule k (globalSectionsOverField k f M))
    {n : ℕ} (s : Fin (n+1) → Γ(M, ⊤)) (hs : GeneratesStalks s)
    [IsClosedImmersion (toPolynomialModel s hs f)] (i : Fin (n+1))
    (fullChart : nvCover s i = ⊤) (incl : ∀ j, s j ∈ U)
    (dim : Module.finrank k U + 1 = Module.finrank k (globalSectionsOverField k f M)) :
    quadraticSectionSpan f M U = ⊤ := by
  classical
  letI := (ellipticGroundHom f).toAlgebra
  let e := LinearEquiv.ofBijective (ellipticFrameMap f M (s i))
    (ellipticFrameMap_bijective f M (s i) fullChart)
  letI : FiniteDimensional k Γ(Z, ⊤) := e.symm.finiteDimensional
  let W := U.map e.symm.toLinearMap
  have mem (x : Γ(Z, ⊤)) : x ∈ W ↔ e x ∈ U :=
    Submodule.mem_map_equiv U (e := e.symm)
  have one : (1 : Γ(Z, ⊤)) ∈ W := (mem 1).mpr (by
    change (1 : Γ(Z, ⊤)) • s i ∈ U
    simpa only [one_smul] using incl i)
  let P := fun (V : Z.Opens) (hv : V ≤ nvCover s i) =>
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra
    Algebra.adjoin k (Set.range fun j => div (s i) hv (resT V (s j))) = ⊤
  have transfer (V : Z.Opens) (hV : V = nvCover s i) (hv : V ≤ nvCover s i) : P V hv := by
    subst V
    exact ellipticCut_adjoin_chart_ratios s hs f i
  let v := fun j => div (s i) fullChart.ge (resT (⊤ : Z.Opens) (s j))
  have gen : Algebra.adjoin k (Set.range v) = ⊤ := transfer ⊤ fullChart.symm fullChart.ge
  have genW : Algebra.adjoin k (W : Set Γ(Z, ⊤)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply Algebra.adjoin_mono
    rintro _ ⟨j, rfl⟩
    apply (mem (v j)).mpr
    have d : v j • resT (⊤ : Z.Opens) (s i) = resT (⊤ : Z.Opens) (s j) :=
      div_smul (s i) fullChart.ge (resT (⊤ : Z.Opens) (s j))
    change v j • s i ∈ U
    rw [← resT_top M (s i), d, resT_top]
    exact incl j
  have rankW : Module.finrank k U = Module.finrank k W :=
    (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective U).finrank_eq
  have rankA := e.finrank_eq
  have square : W * W = ⊤ := quadratics_of_codimension_one_coordinates W one (by omega) genW
  let b₂ := polarizationProduct M (s i) (s i)
  letI : Stacks.Ample.IsInvertibleModule Z (M ⊗ M) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule Z (Scheme.Modules.tensorObj M M))
  have b₂gen : nvOpen (M ⊗ M) b₂ = ⊤ := by
    have g := Stacks.SectionProduct.nvOpen_tensorSectionsAt M M (s i) (s i)
    change nvOpen (M ⊗ M) b₂ = nvCover s i ⊓ nvCover s i at g
    exact g.trans ((inf_idem _).trans fullChart)
  let T := ellipticFrameMap f (M ⊗ M) b₂
  have mon : W * W ≤ (quadraticSectionSpan f M U).comap T := by
    refine Submodule.mul_le.mpr (fun x hx y hy => ?_)
    change (x*y) • b₂ ∈ quadraticSectionSpan f M U
    rw [← Stacks.SectionProduct.tensorSectionsAt_smul_smul M M x y (s i) (s i)]
    exact polarizationProduct_mem f M U ((mem x).mp hx) ((mem y).mp hy)
  apply top_unique
  intro z _
  obtain ⟨r, hr⟩ := (ellipticFrameMap_bijective f (M ⊗ M) b₂ b₂gen).2 z
  have h : T r ∈ quadraticSectionSpan f M U := mon (square.symm ▸ Submodule.mem_top)
  exact hr ▸ h

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.AmpleProjectiveImmersion Stacks.ProjectiveSpaceModuli
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance ellipticCurveProductMonoidal (C : Scheme.{u}) :
    MonoidalCategory C.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal C.sheaf.obj C.ringCatSheaf.property

/-- The rank of the image of the complete degree-one system on a regular
zero divisor loses exactly the dimension of the scalar functions, whether
or not the restriction map is surjective. -/
theorem ellipticCut_rank_restriction {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (t : L.sections) (reg : IsRegularSection C.sheaf.obj C.ringCatSheaf.property t) :
    let i := (zeroScheme C L (t.eval (op ⊤))).subschemeι
    Module.finrank k (LinearMap.range (recognitionRestriction f L i)) +
      Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) =
      Module.finrank k (globalSectionsOverField k f L) := by
  intro i
  let φ := L.unitHomEquiv.symm t
  let F := (globalSectionsOverFieldMap k f φ).hom
  let R := recognitionRestriction f L i
  let O := SheafOfModules.unit C.ringCatSheaf
  have inject : Function.Injective F := Scheme.Modules.injective_unitHomEquiv_symm_app_of_isRegularSection L t reg ⊤
  obtain ⟨w, seq⟩ := shortExact_zeroScheme_of_isRegularSection C L t reg
  have ker : LinearMap.ker R = LinearMap.range F := by
    ext y
    change pullbackSectionTop i L y = 0 ↔ ∃ x : globalSectionsOverField k f O, F x = y
    change ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L).app ⊤
      (show Γ(L, ⊤) from y) = 0 ↔ ∃ x : globalSectionsOverField k f O, F x = y
    constructor
    · intro hy
      exact Stacks.Algebraization.exists_app_eq_of_shortExact _ seq ⊤ y hy
    · rintro ⟨x,rfl⟩
      exact congrArg (fun z : O ⟶ _ => z.val.app (op ⊤) x) w
  letI : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k f L
  letI := finiteDimensional_globalSectionsOverField k f L
  have ranks := R.finrank_range_add_finrank_ker
  rw [ker, LinearMap.finrank_range_of_inj inject] at ranks
  rw [← finrank_globalSectionsOverField k f (SheafOfModules.unit C.ringCatSheaf)]
  exact ranks

/-- Add one prescribed coordinate to a basis of the complete linear system.
On a length-two-separating system the resulting projective morphism is still
a closed immersion. The final coordinate is literally the prescribed section. -/
private theorem embedded_six_sections {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (rank : Module.finrank k (globalSectionsOverField k f L) = 5)
    (sep : SurjectsOnDegreeTwo f L) (b : Γ(L, ⊤)) :
    ∃ (w : Fin 6 → Γ(L, ⊤)) (hw : GeneratesStalks w), w (Fin.last 5) = b ∧
      IsClosedImmersion (toPolynomialModel w hw f) := by
  classical
  let S := Spec (.of k)
  letI : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap f)
  letI := moduleFinite_sections_of_isProper f L
  have five : Module.finrank k Γ(L, ⊤) = 5 := by
    unfold globalSectionsOverField at rank
    rw [appLE_top_top_eq_appTop] at rank
    exact rank
  let B := Module.finBasisOfFinrankEq k Γ(L, ⊤) five
  let w : Fin 6 → Γ(L, ⊤) := Fin.lastCases b (fun i => B i)
  have span (x : Γ(L, ⊤)) : x ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin 6) => w i.down) := by
    refine Submodule.span_mono (t := Set.range (fun i : ULift.{u} (Fin 6) => w i.down)) ?_ (B.mem_span x)
    rintro _ ⟨j,rfl⟩
    exact ⟨ULift.up j.castSucc, Fin.lastCases_castSucc j⟩
  have hw : GeneratesStalks w := by
    rw [← generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top f L _ span (generatesStalks_id_of_surjectsOnDegreeTwo f L sep)
  let φ := toProjectiveSpaceOver w hw f
  let M := projectiveSpaceTwistingSheaf 5 S
  obtain ⟨e, he⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver w hw f
  let T := fun j : ULift.{u} (Fin 6) => projectiveSpaceCoordSection 5 S j.down
  have pin (j : ULift.{u} (Fin 6)) : e.hom.app ⊤ (pullbackSectionTop φ M (T j)) = w j.down := by
    rw [← pullbackGlobalSections_eq_pullbackSectionTop]
    exact he j.down
  letI : IsProper (Stacks.Tag01VT.projectiveSpaceHom 5 S) := projectiveSpaceOver_isProper 5 S
  letI : IsClosedImmersion φ := isClosedImmersion_of_pinned_of_span f
    (Stacks.Tag01VT.projectiveSpaceHom 5 S) φ (toProjectiveSpaceOver_fst w hw f) M L e T _ pin span sep
  exact ⟨w, hw, Fin.lastCases_last, inferInstanceAs (IsClosedImmersion (φ ≫ (polynomialComparison k 5).iso.hom))⟩

private theorem closed_immersion_restricted_tuple {k : Type u} [Field k]
    {C D : Scheme.{u}} (f : C ⟶ Spec (.of k)) (L : C.Modules)
    [Stacks.Ample.IsInvertibleModule C L] (i : D ⟶ C) [IsClosedImmersion i]
    {n : ℕ} (w : Fin (n+1) → Γ(L, ⊤)) (hw : GeneratesStalks w)
    [IsClosedImmersion (toPolynomialModel w hw f)]
    (hv : GeneratesStalks (fun j => pullbackGlobalSections i L (w j))) :
    IsClosedImmersion (toPolynomialModel (fun j => pullbackGlobalSections i L (w j)) hv (i ≫ f)) := by
  let v := fun j => pullbackGlobalSections i L (w j)
  have comp : i ≫ toProjectiveSpaceOver w hw f = toProjectiveSpaceOver v hv (i ≫ f) := by
    apply pullback.hom_ext
    · rw [Category.assoc, toProjectiveSpaceOver_fst, toProjectiveSpaceOver_fst]
    · rw [Category.assoc, toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
      exact comp_toProjectiveSpaceAtUniverse w hw i hv
  have full : i ≫ toPolynomialModel w hw f = toPolynomialModel v hv (i ≫ f) := by
    change i ≫ toProjectiveSpaceOver w hw f ≫ _ = toProjectiveSpaceOver v hv (i ≫ f) ≫ _
    rw [← Category.assoc, comp]
  rw [← full]
  infer_instance

/-- Quadratic normal generation for a proper, possibly nonreduced embedded
degree-five curve with scalar constants, five complete linear sections,
and separation of length two. All these inputs hold on a regular pair on the
intrinsic threefold. -/
theorem ellipticCurve_quadratic_sections {k : Type u} [Field k] [IsAlgClosed k] [Infinite k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim C ≤ 1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (one : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (five : Module.finrank k (globalSectionsOverField k f L) = 5)
    (deg : invertibleCurveDegree k f hd L = 5) (sep : SurjectsOnDegreeTwo f L) :
    quadraticSectionSpan f L ⊤ = ⊤ := by
  classical
  have gen := generatesStalks_id_of_surjectsOnDegreeTwo f L sep
  obtain ⟨t, reg⟩ := ellipticCut_exists_regular_section f L gen
  obtain ⟨b, cover⟩ := ellipticCut_exists_covering_section f hd L gen t reg
  obtain ⟨w, hw, last, closed⟩ := embedded_six_sections f L five sep b
  letI := closed
  let D := zeroScheme C L (t.eval (op ⊤))
  let i := D.subschemeι
  let M := (Scheme.Modules.pullback i).obj L
  let q := i ≫ f
  letI : IsProper q := inferInstanceAs (IsProper (D.subschemeι ≫ f))
  letI : Stacks.Ample.IsInvertibleModule D.subscheme M := isInvertible_pullbackObj i L
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k q M
  letI := finiteDimensional_globalSectionsOverField k q M
  let v := fun j => pullbackGlobalSections i L (w j)
  have hv : GeneratesStalks v := generatesStalks_pullbackGlobalSections' i L w hw
  letI : IsClosedImmersion (toPolynomialModel v hv q) := closed_immersion_restricted_tuple f L i w hw hv
  have full : nvCover v (Fin.last 5) = ⊤ := by
    change nvOpen M (pullbackGlobalSections i L (w (Fin.last 5))) = ⊤
    rw [last, show nvOpen M (pullbackGlobalSections i L b) = i ⁻¹ᵁ nvOpen L b from
      Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections i L b]
    apply top_unique
    intro x _
    have supp : i x ∈ D.supportSet := by
      have h : i x ∈ Set.range D.subschemeι := ⟨x,rfl⟩
      rwa [D.range_subschemeι] at h
    have hn : i x ∉ nvOpen L (t.eval (op ⊤)) := fun y =>
      ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L _ (i x)).mp y) supp
    have both : i x ∈ nvOpen L (t.eval (op ⊤)) ⊔ nvOpen L b := by rw [cover]; trivial
    exact both.resolve_left hn
  let r := recognitionRestriction f L i
  have dimR := ellipticCut_rank_restriction f L t reg
  change Module.finrank k (LinearMap.range r) + _ = _ at dimR
  rw [one, five] at dimR
  have dimM : (Module.finrank k (globalSectionsOverField k q M) : ℤ) = 5 := by
    rw [finrank_globalSectionsOverField]
    exact (invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme_of_isRegularSection
      k f hd L t reg (forall_finiteDimensional_cohomologyOverField_unit k f)).symm.trans deg
  apply quadraticSectionSpan_of_regular_cut f L t reg
  apply quadraticSectionSpan_of_framed_closed_chart q M (LinearMap.range r) v hv (Fin.last 5) full
  · intro j
    exact ⟨w j, (pullbackGlobalSections_eq_pullbackSectionTop i L (w j)).symm⟩
  · have dimNat : Module.finrank k (globalSectionsOverField k q M) = 5 := by exact_mod_cast dimM
    exact dimR.trans dimNat.symm

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Opposite
open Stacks.ProjectiveFromSections
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance ellipticThreefoldMonoidal (C : Scheme.{u}) :
    MonoidalCategory C.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal C.sheaf.obj C.ringCatSheaf.property

/-- All actual sections of the tensor square of a primitive degree-five
index-two polarization are sums of products of linear sections, on the
original threefold over the given field. -/
theorem degreeFive_quadratic_sections {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5)
    (primitive : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H hH))) :
    quadraticSectionSpan s H ⊤ = ⊤ := by
  classical
  have high : 3 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H := by rw [cube]; decide
  have free := degreeFiveNoFixedDivisor s hd H ample square cube primitive
  have gen := indexTwoPolarization_generates_of_noFixed s hd H ample square high free
  obtain ⟨t, reg⟩ := ellipticCut_exists_regular_section s H gen
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let p := i ≫ s
  let G := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  have genG : GeneratesStalks (fun w : Γ(G, ⊤) => w) := by
    let w := fun a : Γ(H, ⊤) => pullbackGlobalSections i H a
    have gp : GeneratesStalks w := generatesStalks_pullbackGlobalSections' i H (fun x : Γ(H, ⊤) => x) gen
    apply generatesStalks_of_forall_exists_mem_nonvanishingLocus G (fun a => a)
    intro x
    obtain ⟨a, ha⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks w gp x
    exact ⟨w a, ha⟩
  obtain ⟨z, rz⟩ := ellipticCut_exists_regular_section p G genG
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  let q := j ≫ p
  let N := (Scheme.Modules.pullback j).obj G
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ p))
  obtain ⟨d,one,_,deg⟩ := quadricsRegularSectionCurve s hd H ample square t reg z rz
  obtain ⟨both, rank⟩ := quadricsRegularPairRestriction s hd H ample square t reg z rz
  have sep := indexTwoRegularPair_separates s hd H ample square high t reg z rz
  have dim : Module.finrank k (globalSectionsOverField k q N) = 5 := by
    change (Module.finrank k (globalSectionsOverField k q N) : ℤ) = _ at rank
    rw [cube] at rank
    exact_mod_cast rank
  have base : quadraticSectionSpan q N ⊤ = ⊤ :=
    ellipticCurve_quadratic_sections q d.le N one dim (deg.trans cube) sep
  have sur₂ : Function.Surjective (recognitionRestriction p G j) := by
    intro y
    obtain ⟨w,hw⟩ := both.of_comp y
    exact ⟨w, (pullbackGlobalSections_eq_pullbackSectionTop j G w).symm.trans hw⟩
  have middle : quadraticSectionSpan p G ⊤ = ⊤ := by
    apply quadraticSectionSpan_of_regular_cut p G z rz
    rw [LinearMap.range_eq_top.mpr sur₂]
    exact base
  have sur₁ : Function.Surjective (recognitionRestriction s H i) := by
    let one := recognitionConstantRank s
    have onto := (restriction_to_regular_member s H t reg one
      (recognitionStructureCohomology s hd H ample square 1 (by decide))).1
    intro y
    obtain ⟨w,hw⟩ := onto y
    exact ⟨w, (pullbackGlobalSections_eq_pullbackSectionTop i H w).symm.trans hw⟩
  apply quadraticSectionSpan_of_regular_cut s H t reg
  rw [LinearMap.range_eq_top.mpr sur₁]
  exact middle

end FanoThreefolds.PanelB
end
