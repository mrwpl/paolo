import FanoThreefolds

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open scoped TensorProduct

universe u v w z
namespace FanoThreefolds.PanelE.CentreFieldAudit
attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra

#check @residualProduct_canonical.{u}
#check @residualProduct_completeBaseIdeal.{u}
#check @residualProduct_closedPoint_codimension.{u}
#check @resolved_system_first_coefficient.{u}
#check @pointBase_chartDimension_fieldExtension
#check @pointBase_dimension_eq_of_common_quotientCharts
#check @pointBase_proj_comap_surjective

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {T : Scheme.{u}} (π : T ⟶ Spec (.of K)) [IsVariety K π] [Smooth π]
    (d : topologicalKrullDim T = 3) :
    let l := projToSpecCoeff K 1
    Nonempty (Scheme.Hom.relativeDifferentialForms (pullback.fst π l ≫ π) 4 ≅
      Stacks.SheafOfModules.schemeTensor (pullback π l)
        ((Scheme.Modules.pullback (pullback.fst π l)).obj (Scheme.Hom.relativeDifferentialForms π 3))
        ((Scheme.Modules.pullback (pullback.snd π l)).obj (twistingSheaf (polyGrading K 1) (-2)))) :=
  residualProduct_canonical π d

example {K : Type u} [Field K] {T : Scheme.{u}} (π : T ⟶ Spec (.of K))
    (M : T.Modules) [Stacks.Ample.IsInvertibleModule T M] :
    let f := pullback.fst π (projToSpecCoeff K 1)
    let N := (Scheme.Modules.pullback f).obj M
    letI := isInvertible_pullbackObj f M
    (⨆ t : Γ(N,⊤), zeroScheme _ N t) = (⨆ s : Γ(M,⊤), zeroScheme T M s).comap f :=
  residualProduct_completeBaseIdeal π M

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {T : Scheme.{u}} (π : T ⟶ Spec (.of K)) [IsVariety K π] [Smooth π]
    (d : topologicalKrullDim T = 3) (t : T) (h : IsClosed ({t} : Set T)) :
    let l := projToSpecCoeff K 1
    let W : Scheme.{u} := pullback π l
    let f := pullback.fst π l
    let J : W.IdealSheafData := (Scheme.IdealSheafData.vanishingIdeal (⟨{t},h⟩ : Closeds T)).comap f
    IsIntegral J.subscheme ∧ Smooth (J.subschemeι ≫ f ≫ π) ∧ topologicalKrullDim J.subscheme = 1 ∧
      ∃ hJ : IsIrreducible (J.support : Set W),
        codimension (⟨_,hJ,J.support.isClosed⟩ : IrreducibleCloseds W) = 3 :=
  residualProduct_closedPoint_codimension π d t h

open MMP.Mori in
example {K : Type u} [Field K] {T : Scheme.{u}} [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {π : T ⟶ Spec (.of K)} [QuasiCompact π]
    {n m l : ℕ} {can D : Divisor T} {Δ : QDivisor T} {a : ℚ}
    {V : Scheme.{u}} [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {p : V ⟶ T} {P : Fin l → MMP.Mori.PrimeDivisor V}
    {disc tiebreak : Fin l → ℚ} {mult : Fin l → ℕ}
    (resolution : IsBasepointFreeAdaptedResolution π n can Δ D a m p P disc tiebreak mult)
    (hasBase : ¬(m • D).IsBasepointFree) :
    ∃ c : ℚ, ∃ j : Fin l, 0 < c ∧ 0 < mult j ∧ disc j - c * (mult j : ℚ) = -1 ∧
      (∀ i, -1 ≤ disc i - c * (mult i : ℚ)) ∧
      (∀ q : ℚ, (∀ i, -1 ≤ disc i - q * (mult i : ℚ)) → q ≤ c) ∧
      (∀ i, 0 < mult i → 1 + disc i ≤ (mult i : ℚ) → c ≤ 1) ∧
      p.base '' (P j).support ⊆ ((m • D).baseLocus : Set T) :=
  resolved_system_first_coefficient resolution hasBase

example (E : Type u) (K : Type v) (R : Type w) [Field E] [Field K] [CommRing R]
    [Algebra E K] [Algebra E R] [Algebra.FiniteType E R] (B : Ideal R) :
    ringKrullDim ((K ⊗[E] R) ⧸ B.map (Algebra.TensorProduct.includeRight (R := E) (A := K)).toRingHom)
      = ringKrullDim (R ⧸ B) :=
  pointBase_quotientChartDimension_fieldExtension E K R B

example {T : Scheme.{u}} (J : T.IdealSheafData) {α : Type v} (C : α → T.affineOpens)
    (covers : ∀ x : T, ∃ a, x ∈ (C a).1) :
    topologicalKrullDim J.subscheme = ⨆ a : α, ringKrullDim (Γ(T,(C a).1) ⧸ J.ideal (C a)) :=
  pointBase_dimension_on_affineCharts J C covers

open HomogeneousIdeal Graded in
example {A : Type u} {B : Type v} {σ : Type w} {τ : Type z}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]
    (f : G →+*ᵍ H) (e : (irrelevant G).map f = irrelevant H)
    (onto : ∀ p : PrimeSpectrum A, ∃ q : PrimeSpectrum B, PrimeSpectrum.comap f.toRingHom q = p) :
    ∀ p : ProjectiveSpectrum G, ∃ q : ProjectiveSpectrum H,
      AlgebraicGeometry.ProjectiveSpectrum.comap f e.ge q = p :=
  pointBase_proj_comap_surjective f e onto

#check @anticanonicalGeneration_iff_closed_firstJet.{u}
#check @sectionlessCentre_projects_through_SteinCurve.{u}
#check @PointProjAtlas.exists_overAmbientIso.{u}
#check @pointBase_chartPoint_stalkPow_iff
open Stacks.ProjectiveFromSections in
example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of K)) [IsProjectiveVariety K π] [Smooth π]
    (dimV : topologicalKrullDim V = 3) :
    let N := sheafDual (Scheme.Hom.relativeDifferentialForms π 3)
    letI inv := PanelG.threefoldAnticanonicalInvertible π dimV
    let c := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).2 inv
    Scheme.Modules.IsAmple V N → MMP.Mori.picardNumber π = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ D : V.picardGroup, V.picardClass N c = n • D} 1 →
    (GeneratesStalks (id : Γ(N,⊤) → Γ(N,⊤)) ↔
      ∀ p : V, IsClosed ({p} : Set V) → ∃ t : Γ(N,⊤),
        ¬ AlgebraicGeometry.IdealSheafData.stalk (zeroScheme V N t) p ≤
          IsLocalRing.maximalIdeal (V.presheaf.stalk p)^2) :=
  anticanonicalGeneration_iff_closed_firstJet π dimV

example {K : Type u} [Field K] [IsAlgClosed K] {V R : Scheme.{u}}
    (π : V ⟶ Spec (.of K)) [IsProper π] (f : R ⟶ V)
    [IsVariety K (f ≫ π)] [IsProper (f ≫ π)] [IsNormal R]
    (N : V.Modules) [Stacks.Ample.IsInvertibleModule V N] (a : Scheme.Modules.IsAmple V N)
    (J : V.IdealSheafData) (d : topologicalKrullDim J.subscheme ≤ 1)
    (within : Set.range f ⊆ (J.support : Set V))
    (emptySections : Subsingleton Γ((Scheme.Modules.pullback f).obj N,⊤)) :
    ∃ (C : Scheme.{u}) (r : R ⟶ C) (ι : C ⟶ V), r ≫ ι = f ∧
      ∃ (_ : IsIntegral C) (_ : IsGorenstein C) (_ : IsProper (ι ≫ π))
        (_ : topologicalKrullDim C = 1),
      let L := (Scheme.Modules.pullback ι).obj N
      letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback ι.toLRSHom.toShHom N
      IsIso r.c ∧ Scheme.Modules.IsAmple C L ∧
      Subsingleton Γ((Scheme.Modules.pullback r).obj L, ⊤) ∧
      ¬ IsZero (Hgroup R.ringCatSheaf ⊤ 1
        ((Scheme.Modules.pullback r).obj (Stacks.Duality.dualizingSheafOverField (ι ≫ π)))) :=
  sectionlessCentre_projects_through_SteinCurve π f N a J d within emptySections

open Stacks.HomogeneousIdeal in
example {K : Type u} [Field K] {n : ℕ} {Z : Scheme.{u}}
    (j : Z ⟶ Proj (polyGrading K n)) [IsClosedImmersion j]
    (I : HomogeneousIdeal (polyGrading K n))
    (hI : I.toIdeal = Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.idealOfClosedSubscheme
      (polyGrading K n) j) :
    ∃ e : Z ≅ Proj (quotientGrading I), e.hom ≫ PointProjAtlas.quotientInclusion I = j :=
  PointProjAtlas.exists_overAmbientIso j I hI

example {E : Type u} [Field E] (K : Type v) [Field K] [Algebra E K] {R : Type w}
    [CommRing R] [Algebra E R] (x : R →ₐ[E] E) (a : R) (n : ℕ) :
    let p := RingHom.ker x
    let q := RingHom.ker (pointBase_chartPoint K x)
    letI : p.IsMaximal := RingHom.ker_isMaximal_of_surjective x
      (fun c => ⟨algebraMap E R c,x.commutes c⟩)
    letI : q.IsMaximal := RingHom.ker_isMaximal_of_surjective (pointBase_chartPoint K x)
      (fun c => ⟨(1 : R) ⊗ₜ[E] c, by simp [pointBase_chartPoint_tmul]⟩)
    algebraMap (R ⊗[E] K) (Localization.AtPrime q) (algebraMap R (R ⊗[E] K) a) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime q)^n ↔
      algebraMap R (Localization.AtPrime p) a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p)^n :=
  pointBase_chartPoint_stalkPow_iff K x a n

end FanoThreefolds.PanelE.CentreFieldAudit
end

#print axioms FanoThreefolds.PanelE.residualProduct_isIso_c
#print axioms FanoThreefolds.PanelE.residualProduct_sections_bijective
#print axioms FanoThreefolds.PanelE.residualProduct_completeBaseIdeal
#print axioms FanoThreefolds.PanelE.residualProduct_double_point
#print axioms FanoThreefolds.PanelE.residualProduct_canonical
#print axioms FanoThreefolds.PanelE.residualProduct_closedPoint_line
#print axioms FanoThreefolds.PanelE.residualProduct_closedPoint_codimension
#print axioms FanoThreefolds.PanelE.residualCentre_pullback_zero
#print axioms FanoThreefolds.PanelE.residualCentre_sections_subsingleton
#print axioms FanoThreefolds.PanelE.residualCentre_sections_subsingleton_of_unit
#print axioms FanoThreefolds.PanelE.residualCentre_rationalFiber_trivial
#print axioms FanoThreefolds.PanelE.residualCentre_rationalFiber_nontrivial
#print axioms FanoThreefolds.PanelE.residualCentre_projection_not_point
#print axioms FanoThreefolds.PanelE.residualCentre_factors_of_singleton
#print axioms FanoThreefolds.PanelE.residualCentre_cartier_gap_for
#print axioms FanoThreefolds.PanelE.residualCentre_divisorial_gap
#print axioms FanoThreefolds.PanelE.residualCentre_cartier_cohomology
#print axioms FanoThreefolds.PanelE.positive_resolved_component_maps_into_base
#print axioms FanoThreefolds.PanelE.resolved_system_first_coefficient
#print axioms FanoThreefolds.PanelE.pointBase_chartDimension_fieldExtension
#print axioms FanoThreefolds.PanelE.pointBase_quotientChartDimension_fieldExtension
#print axioms FanoThreefolds.PanelE.pointBase_dimension_on_affineCharts
#print axioms FanoThreefolds.PanelE.pointBase_dimension_eq_of_common_quotientCharts
#print axioms FanoThreefolds.PanelE.pointBase_proj_comap_surjective
#print axioms FanoThreefolds.PanelE.pointBase_presentedChartEquiv
#print axioms FanoThreefolds.PanelE.pointBase_presentedChartEquiv_tmul_mk
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_iff_closed_firstJet
#print axioms FanoThreefolds.PanelE.exists_minimal_divisorCentre_under
#print axioms FanoThreefolds.PanelE.closedImmersion_factored_product
#print axioms FanoThreefolds.PanelE.ampleOn_factored_product
#print axioms FanoThreefolds.PanelE.exists_dualizingObstruction_on_steinCurve
#print axioms FanoThreefolds.PanelE.sectionless_projection_image_curve
#print axioms FanoThreefolds.PanelE.sectionlessCentre_projects_through_SteinCurve
#print axioms FanoThreefolds.PanelE.PointProjAtlas.equationsIdeal
#print axioms FanoThreefolds.PanelE.PointProjAtlas.quotientInclusion
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_overAmbientIso
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartEquations
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartPresentation_kernel
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartSectionsEquiv
#print axioms FanoThreefolds.PanelE.PointProjAtlas.coordRatio
#print axioms FanoThreefolds.PanelE.PointProjAtlas.overlap_eq_basicOpen
#print axioms FanoThreefolds.PanelE.PointProjAtlas.overlap_localizations
#print axioms FanoThreefolds.PanelE.pointBase_chartPoint
#print axioms FanoThreefolds.PanelE.pointBase_chartPoint_tmul
#print axioms FanoThreefolds.PanelE.pointBase_chartPoint_ker
#print axioms FanoThreefolds.PanelE.pointBase_chartPoint_pow_iff
#print axioms FanoThreefolds.PanelE.pointBase_local_order_iff
#print axioms FanoThreefolds.PanelE.pointBase_chartPoint_stalkPow_iff
#print axioms FanoThreefolds.PanelE.pointBase_chart_base_dimension
