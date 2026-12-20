import FanoThreefolds.NativeGenusBoundSubsystemCharts
import StacksFrontier.AlgebraicGeometry.Variety.ImageDimension

/-! A minimal failure of the product bound gives a smooth projective
threefold. The coordinates and products on each chart are those of
the original system, even at points outside the rational map's range. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Module TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v w t
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open GenericLine LowGenus Point

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance imageProductTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k : Type u} [Field k] {Y Z : Scheme.{u}} {m n : ℕ}
    {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W]

/-- A realization of the linear functions and their products in the
actual affine coordinate ring. No condition is placed on the values
of the second map on a complement of the span of products. -/
def ChartProducts (μ : V →ₗ[k] V →ₗ[k] W) (b : Basis (Fin (m+1)) k V)
    (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (i : Fin (m+1)) : Prop :=
  letI := chartAlgebra z i
  ∃ r : V →ₗ[k] chart z i, ∃ T : W →ₗ[k] chart z i,
    Function.Injective r ∧ (∀ l, r (b l) = coordRatio z i l) ∧
    ∀ x y, T (μ x y) = r x * r y

private theorem transfer_products (μ : V →ₗ[k] V →ₗ[k] W) (b : Basis (Fin (m+1)) k V)
    (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (i : Fin (m+1))
    {A : Type t} [CommRing A] [Algebra k A] (r : V →ₗ[k] A) (T : W →ₗ[k] A)
    (inj : Function.Injective r) (prod : ∀ x y, T (μ x y) = r x * r y) :
    letI := chartAlgebra z i
    ∀ E : chart z i ≃ₐ[k] imageRing r b, (∀ l, E (coordRatio z i l) = imageForms r b (b l)) →
      ChartProducts μ b z i := by
  letI := chartAlgebra z i
  intro E values
  let L := imageForms r b
  let P := (imageRing r b).toSubmodule.comap T
  let A₀ : P →ₗ[k] imageRing r b :=
    (T.comp P.subtype).codRestrict (imageRing r b).toSubmodule (fun x => x.property)
  obtain ⟨S,hS⟩ := A₀.exists_extend
  have mult (x y : V) : S (μ x y) = L x * L y := by
    have mem : μ x y ∈ P := by
      change T (μ x y) ∈ imageRing r b
      rw [prod]
      exact (imageRing r b).mul_mem (L x).property (L y).property
    have eq : S (μ x y) = A₀ ⟨_,mem⟩ := DFunLike.congr_fun hS ⟨_,mem⟩
    exact eq.trans (Subtype.ext (prod x y))
  refine ⟨E.symm.toLinearMap.comp L,E.symm.toLinearMap.comp S,
    E.symm.injective.comp (fun _ _ h => inj (congrArg Subtype.val h)),?_,?_⟩
  · intro l
    exact E.symm_apply_eq.mpr (values l).symm
  · intro x y
    exact (congrArg E.symm (mult x y)).trans (map_mul E.symm _ _)

theorem projective_image [IsIntegral Z] (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    [IsClosedImmersion z] : IsProjectiveVariety k (z ≫ projToSpecCoeff k m) := by
  let p := projToSpecCoeff k m
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k m
  letI : IsVariety k (z ≫ p) := { toIsIntegral := inferInstance }
  let a := (polynomialComparison k m).iso
  have tri : a.hom ≫ p = (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k m).toBase
  exact (isProjectiveVariety_iff k (z ≫ p)).mpr ⟨inferInstance,⟨m,z ≫ a.inv,inferInstance,
    by rw [Category.assoc,← tri,a.inv_hom_id_assoc]⟩⟩

private theorem smooth_of_charts (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    [IsClosedImmersion z] (smooth : ∀ i, letI := chartAlgebra z i; Algebra.Smooth k (chart z i)) :
    Smooth (z ≫ projToSpecCoeff k m) := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) (Q := RingHom.Smooth)
    (fun i => ⟨subschemeChart z i,isAffineOpen_subschemeChart z i⟩)
    (iSup_subschemeChart_eq_top z) fun i => ?_
  let ψ := ((z ≫ projToSpecCoeff k m).appLE ⊤ (subschemeChart z i) le_top).hom
  let e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have sm : RingHom.Smooth (ψ.comp e.toRingHom) := smooth i
  have finish := RingHom.Smooth.respectsIso.2 (ψ.comp e.toRingHom) e.symm sm
  rwa [RingHom.comp_assoc,show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
    RingHom.ext e.apply_symm_apply,RingHom.comp_id] at finish

private theorem image_dimension [NoetherianSpace Y] (s : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (dy : topologicalKrullDim Y = 3) (U : Y.Opens)
    (g : U.toScheme ⟶ Z) [IsDominant g]
    (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion z]
    (tri : g ≫ z ≫ projToSpecCoeff k m = U.ι ≫ s)
    (big : 3 ≤ ringKrullDim (chart z 0)) : topologicalKrullDim Z = 3 := by
  letI : NoetherianSpace U.toScheme := NoetherianSpace.set (U : Set Y)
  have top := topologicalKrullDim_closure_range_le k g (U.ι ≫ s) (z ≫ projToSpecCoeff k m) tri
  have dense : closure (Set.range g.base) = (Set.univ : Set Z) := g.denseRange.closure_range
  rw [dense,topologicalKrullDim_univ] at top
  let A := subschemeChart z 0
  have aff := isAffineOpen_subschemeChart z 0
  have dim : topologicalKrullDim A.toScheme = ringKrullDim (chart z 0) :=
    (IsHomeomorph.topologicalKrullDim_eq _ aff.isoSpec.hom.homeomorph.isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  exact le_antisymm (top.trans (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_eq dy))
    (big.trans (dim.ge.trans A.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le))

variable [IsAlgClosed k] [CharZero k] [FiniteDimensional k V] [FiniteDimensional k W]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3)

set_option maxHeartbeats 600000 in
private theorem critical_chart (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (μ : V →ₗ[k] V →ₗ[k] W) (crit : Critical μ) (b : Basis (Fin (m+1)) k V)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (e : cutTwist j 1 ≅ H) (f : V →ₗ[k] polyGrading k (n+6) 1) (inj : Function.Injective f)
    (ne : ∀ i, e.hom.app ⊤ (restrictForms j 1 (f (b i))) ≠ 0)
    (T : W →ₗ[k] globalSectionsOverField k s (H ⊗ H)) (iT : Function.Injective T)
    (prod : ∀ x y, T (μ x y) = productMap s H (e.hom.app ⊤ (restrictForms j 1 (f x)))
      (e.hom.app ⊤ (restrictForms j 1 (f y))))
    {X : Scheme.{u}} [IsIntegral X] (π : X ⟶ Y) [IsDominant π] [IsIntegral Z]
    (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion z]
    (g : X ⟶ Z) [IsDominant g] (tri : g ≫ z ≫ projToSpecCoeff k m = π ≫ s)
    (p : (Scheme.Modules.pullback g).obj (cutTwist z 1) ≅ (Scheme.Modules.pullback π).obj H)
    (coords : ∀ i, p.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z i)) =
      pullbackGlobalSections π H (e.hom.app ⊤ (restrictForms j 1 (f (b i))))) (i : Fin (m+1)) :
    letI := chartAlgebra z i
    Algebra.Smooth k (chart z i) ∧ 3 ≤ ringKrullDim (chart z i) ∧ ChartProducts μ b z i := by
  letI := chartAlgebra z i
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  let a : Fin (n+7) := 0
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  have big := dimension s dy v large j comp a f inj ((by decide : 5 ≤ 8).trans crit.1)
    (b i) (b.ne_zero i) b
  let d := normalized j a (f (b i)).val
  have nz : d ≠ 0 :=
    (forms_apply j a (f (b i))).symm.trans_ne
      ((map_ne_zero_iff (forms j a) (forms_injective j a s comp)).mpr
        ((map_ne_zero_iff f inj).mpr (b.ne_zero i)))
  letI : IsDomain (Localization.Away d) := Localization.Away.isDomain nz
  obtain ⟨S,_,mult⟩ := normalized_products j a s comp.1 H e f (b i) nz μ T iT prod
  obtain ⟨_,E,values⟩ := system_chart_equiv π g j z H e p a i s comp tri b f nz (ne i) coords
  let r := ratios j a f (b i)
  letI : Algebra.Smooth k (imageRing r b) :=
    critical_smooth μ crit r S mult b (b i) (ratios_self j a f (b i)) big
  exact ⟨Algebra.Smooth.of_equiv E.symm,big.trans_eq (ringKrullDim_eq_of_ringEquiv E.symm.toRingEquiv),
    transfer_products μ b z i r S (ratios_injective j a s comp f inj (b i) (b.ne_zero i))
      mult E values⟩

set_option maxHeartbeats 650000 in
/-- The critical subsystem maps its full domain dominantly to a smooth
integral projective threefold over the original field. -/
theorem critical_image (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (μ : V →ₗ[k] V →ₗ[k] W) (real : Realized s dy μ) (crit : Critical μ)
    (b : Basis (Fin (m+1)) k V) :
    let H : Y.Modules := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    ∃ R : V →ₗ[k] globalSectionsOverField k s H, Function.Injective R ∧
      let U := systemDomain H (fun i => R (b i))
      ∃ (Z : Scheme.{u}) (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (g : U.toScheme ⟶ Z),
        IsClosedImmersion z ∧ IsProjectiveVariety k (z ≫ projToSpecCoeff k m) ∧
        Smooth (z ≫ projToSpecCoeff k m) ∧ topologicalKrullDim Z = 3 ∧ IsDominant g ∧
        g ≫ z ≫ projToSpecCoeff k m = U.ι ≫ s ∧ (∀ i, ChartProducts μ b z i) ∧
        ∃ p : (Scheme.Modules.pullback g).obj (cutTwist z 1) ≅ (Scheme.Modules.pullback U.ι).obj H,
          ∀ i, p.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z i)) =
            pullbackGlobalSections U.ι H (R (b i)) := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := ⟨⟩
  letI : NoetherianSpace Y := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := Y)
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  obtain ⟨R,T,iR,iT,prod⟩ := real
  obtain ⟨j,hj,comp⟩ := embedded_at_volume s dy n v
  letI := hj
  obtain ⟨e⟩ := comp.2.1
  obtain ⟨f,inj,lin⟩ := lift_subsystem j s comp e R iR
  let w : Fin (m+1) → Γ(H,⊤) := fun i => R (b i)
  let U := systemDomain H w
  have ne (i) : w i ≠ 0 := (map_ne_zero_iff R iR).mpr (b.ne_zero i)
  obtain ⟨Z,z,g,hZ,hz,hg,tri,p,hp⟩ := system_image s H w (ne 0)
  letI := hZ
  letI := hz
  letI := hg
  have mem : genericPoint Y ∈ U := by
    change genericPoint Y ∈ ⨆ i, Stacks.NonvanishingOpen.nonvanishingOpen Y H (w i)
    exact Opens.mem_iSup.mpr ⟨0,generic_nonvanishing H _ (ne 0)⟩
  letI : Nonempty U.toScheme := ⟨⟨_,mem⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : IsDominant U.ι := ⟨U.ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have agree (x y : V) : T (μ x y) =
      productMap s H (e.hom.app ⊤ (restrictForms j 1 (f x)))
        (e.hom.app ⊤ (restrictForms j 1 (f y))) :=
    (prod x y).trans (congrArg₂ (fun c d => productMap s H c d) (lin x).symm (lin y).symm)
  have charts := critical_chart s dy v large μ crit b j comp H e f inj
    (fun i => (lin (b i)).trans_ne (ne i)) T iT agree U.ι z g tri p
    (fun i => (hp i).trans (congrArg (fun a : Γ(H,⊤) => pullbackGlobalSections U.ι H a)
      (lin (b i)).symm))
  exact ⟨R,iR,Z,z,g,hz,projective_image z,smooth_of_charts z (fun i => (charts i).1),
    image_dimension s dy U g z tri (charts 0).2.1,hg,tri,fun i => (charts i).2.2,p,hp⟩

end
end FanoThreefolds.PanelE.GenusBound.Ratio
