import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.DvrCycleClasses
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
import StacksFrontier.AlgebraicGeometry.Perfect.InvertibleFibreEulerConstant
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

namespace DelPezzo

noncomputable section

/-- Every invertible sheaf on the generic fibre of a smooth proper scheme over a
discrete valuation ring extends to an invertible sheaf on the total scheme. -/
theorem exists_invertibleExtension_genericFibre_of_dvr
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [Smooth f] [IsProper f]
    (L : (f.fiber (genericPoint _)).Modules)
    [SheafOfModules.IsInvertible (f.fiber (genericPoint _)).presheaf
      (f.fiber (genericPoint _)).ringCatSheaf.2 L] :
    ∃ (M : X.Modules), SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M ∧
      Nonempty ((Scheme.Modules.pullback (f.fiberι (genericPoint _))).obj M ≅ L) := by
  let g := f.fiberι (genericPoint _)
  letI : IsOpenImmersion g := Stacks.Chow.isOpenImmersion_fiberι_genericPoint f
  let e := g.isoOpensRange
  let U := g.opensRange
  let L' := (Scheme.Modules.pullback e.inv).obj L
  letI : SheafOfModules.IsInvertible U.toScheme.sheaf.obj U.toScheme.ringCatSheaf.property L' :=
    Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback e.inv L
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := {}
  have hr := ((isRegular_iff_regular_stalks X).mp (isRegular_of_smooth_over_regular f)).2
  obtain ⟨M, hM, ⟨β⟩⟩ := exists_isInvertible_pullback_iso_of_uniqueFactorization U L' (fun x _ => by
    letI := hr x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _)
  refine ⟨M, hM, ⟨?_⟩⟩
  exact (Scheme.Modules.pullbackCongr g.isoOpensRange_hom_ι.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp e.hom U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso β.symm ≪≫
    (Scheme.Modules.pullbackComp e.hom e.inv).app L ≪≫
    (Scheme.Modules.pullbackCongr e.hom_inv_id).app L ≪≫
    (Scheme.Modules.pullbackId _).app L

/-- An invertible sheaf whose Euler characteristic and the structure-sheaf Euler
characteristic satisfy the indicated numerical predicate, in that order. -/
def HasEulerLineBundle (P : ℤ → ℤ → Prop) {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ L : X.Modules, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L ∧
    P (eulerSum k s L) (eulerSum k s (SheafOfModules.unit X.ringCatSheaf))

/-- An over-field isomorphism preserves both Euler characteristics. -/
theorem hasEulerLineBundle_of_iso {P : ℤ → ℤ → Prop} {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k)) (e : X ≅ Y) (he : e.hom ≫ t = s)
    (h : HasEulerLineBundle P t) : HasEulerLineBundle P s := by
  obtain ⟨L, hL, hP⟩ := h
  letI := hL
  refine ⟨(Scheme.Modules.pullback e.hom).obj L, inferInstance, ?_⟩
  have hO : eulerSum k s (SheafOfModules.unit X.ringCatSheaf) =
      eulerSum k t (SheafOfModules.unit Y.ringCatSheaf) :=
    (eulerSum_congr k s (Scheme.Modules.pullbackUnitIso e.hom)).symm.trans
    (eulerSum_pullback_iso_hom k e s t he (SheafOfModules.unit Y.ringCatSheaf))
  exact (congrArg₂ P (eulerSum_pullback_iso_hom k e s t he L) hO).mpr hP

/-- Both Euler characteristics are constant on a connected proper flat family. The
fibres may be taken over different fields and in any cartesian presentation. -/
theorem lineBundleEulerValues_fieldValuedFibres_eq {X S X₁ X₂ : Scheme.{u}} [PreconnectedSpace S]
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    (p₁ : Spec (.of k₁) ⟶ S) (g₁ : X₁ ⟶ X) (s₁ : X₁ ⟶ Spec (.of k₁)) (h₁ : IsPullback g₁ s₁ f p₁)
    (p₂ : Spec (.of k₂) ⟶ S) (g₂ : X₂ ⟶ X) (s₂ : X₂ ⟶ Spec (.of k₂)) (h₂ : IsPullback g₂ s₂ f p₂)
    (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    eulerSum k₁ s₁ ((Scheme.Modules.pullback g₁).obj M) = eulerSum k₂ s₂ ((Scheme.Modules.pullback g₂).obj M) ∧
      eulerSum k₁ s₁ (SheafOfModules.unit X₁.ringCatSheaf) =
        eulerSum k₂ s₂ (SheafOfModules.unit X₂.ringCatSheaf) := by
  have h (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :=
    eulerSum_eq_of_isPullback_of_isInvertible f N p₁ p₂ g₁ s₁ h₁ g₂ s₂ h₂
  exact ⟨h M, (eulerSum_congr k₁ s₁ (Scheme.Modules.pullbackUnitIso g₁)).symm.trans
    ((h (SheafOfModules.unit X.ringCatSheaf)).trans (eulerSum_congr k₂ s₂ (Scheme.Modules.pullbackUnitIso g₂)))⟩

/-- Extend a generic line bundle over a smooth proper DVR family and specialize its
two Euler values to the actual residue field of the closed point. -/
theorem hasEulerLineBundle_specialFibre_of_genericFibre_dvr {P : ℤ → ℤ → Prop}
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [Smooth f] [IsProper f]
    (h : HasEulerLineBundle P (f.fiberToSpecResidueField (genericPoint _))) :
    HasEulerLineBundle P (f.fiberToSpecResidueField (IsLocalRing.closedPoint R)) := by
  let S := Spec (.of R)
  let η := genericPoint S
  let z := IsLocalRing.closedPoint R
  obtain ⟨L, hL, hP⟩ := h
  letI := hL
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_invertibleExtension_genericFibre_of_dvr f L
  letI := hM
  have he := lineBundleEulerValues_fieldValuedFibres_eq f (S.fromSpecResidueField z) (f.fiberι z)
    (f.fiberToSpecResidueField z) (IsPullback.of_hasPullback _ _) (S.fromSpecResidueField η)
    (f.fiberι η) (f.fiberToSpecResidueField η) (IsPullback.of_hasPullback _ _) M
  refine ⟨(Scheme.Modules.pullback (f.fiberι z)).obj M, inferInstance, ?_⟩
  rwa [he.1.trans (eulerSum_congr _ _ e), he.2]

end

end DelPezzo
