import DelPezzo.MinimalReductionProposal
import DelPezzo.ContractionIntersections
import MMP.AlgebraicGeometry.MMP.Abundance.Basic
import MMP.AlgebraicGeometry.Resolution.CommonNormalModel
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.DenseOpenIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo

noncomputable section

/-- Degree one gives an isomorphism on function fields and hence an isomorphism
between dense opens of the specified morphism. -/
private theorem birationalMorphism_of_degree_one {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [Surjective f] [LocallyOfFiniteType f]
    (hdeg : AlgebraicGeometry.degreeOver f = 1) : MMP.Mori.IsBirationalMorphism f := by
  letI := (functionFieldMap f).toAlgebra
  have heq : functionFieldMap f = dominantFunctionFieldMap f :=
    (congrArg CommRingCat.Hom.hom
      (stalkMap_cast_target f (genericPoint X) (map_genericPoint_of_isDominant f))).symm
  rw [AlgebraicGeometry.degreeOver_eq_finrank f heq] at hdeg
  have hbij : Function.Bijective (functionFieldMap f) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg
  let e := Y.presheaf.stalkCongr (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)
  letI : IsIso (e.hom ≫ f.stalkMap (genericPoint X)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  letI : IsIso (f.stalkMap (genericPoint X)) := IsIso.of_isIso_comp_left e.hom _
  letI : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  letI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational f
    (isBirational_of_isIso_stalkMap_genericPoint f) (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE f U V hU.nonempty hV.nonempty hUV hiso

/-- If the pullbacks of two invertible sheaves pair to one, the image has full dimension
and the morphism has function-field degree one. -/
private theorem birationalMorphism_of_surfacePair_one {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [IsProper sX] [IsProper sY]
    (hdX : topologicalKrullDim X = 2) (hdY : topologicalKrullDim Y = 2)
    (f : X ⟶ Y) (hc : f ≫ sY = sX) (L M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (hp : surfacePair sX hdX.le ((Scheme.Modules.pullback f).obj L)
      ((Scheme.Modules.pullback f).obj M) = 1) : MMP.Mori.IsBirationalMorphism f := by
  letI : IsProper (f ≫ sY) := hc ▸ inferInstance
  letI : IsProper f := IsProper.of_comp f sY
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  let H : Fin 2 → Y.Modules := ![L, M]
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (H j) :=
    invertible_pair L M
  letI := invertible_pair ((Scheme.Modules.pullback f).obj L) ((Scheme.Modules.pullback f).obj M)
  let S := (𝟙 X ≫ f).ker.support
  have hnumber : AlgebraicGeometry.intersectionNumber k sX (𝟙 X) 2 hdX.le
      (fun j => (Scheme.Modules.pullback f).obj (H j)) = 1 := by
    rw [← hp]
    unfold surfacePair
    exact AlgebraicGeometry.intersectionNumber_congr_family k sX (𝟙 X) 2 hdX.le
      (funext fun j => by fin_cases j <;> rfl)
  have hfull : (S : Set Y) = Set.univ := by
    by_contra hsmall
    have hlt := topologicalKrullDim_lt_of_isClosed_ne_univ S.isClosed hsmall
      (by rw [hdY]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    have hdim : topologicalKrullDim (𝟙 X ≫ f).image < 2 := hlt.trans_eq hdY
    have hz := AlgebraicGeometry.intersectionNumber_pullback_eq_zero k sX sY f hc
      (𝟙 X) 2 hdX.le H hdim
    omega
  have hdom : DenseRange f := by
    rw [denseRange_iff_closure_range]
    change ((𝟙 X ≫ f).ker.support : Set Y) = Set.univ at hfull
    simpa only [Scheme.Hom.support_ker, Category.id_comp] using hfull
  letI : IsDominant f := ⟨hdom⟩
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI : Surjective (𝟙 X ≫ f) := by simpa using (inferInstance : Surjective f)
  letI : Surjective (𝟙 X ≫ f).imageι := surjective_imageι (𝟙 X ≫ f)
  letI : IsIso (𝟙 X ≫ f).imageι := isIso_of_isClosedImmersion_of_surjective _
  letI : IsIntegral (𝟙 X ≫ f).image := Stacks.Chow.isIntegral_image (𝟙 X ≫ f)
  letI : IsProper (𝟙 X ≫ f).toImage := Stacks.Chow.isProper_toImage (𝟙 X ≫ f)
  have hdim : topologicalKrullDim (𝟙 X ≫ f).image = 2 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(𝟙 X ≫ f).imageι.isEmbedding, (𝟙 X ≫ f).imageι.surjective⟩)).trans hdY
  have hdeg := AlgebraicGeometry.intersectionNumber_pullback_eq_degreeOver_mul k sX sY f hc
    (𝟙 X) 2 hdX H hdim
  rw [hnumber, ← AlgebraicGeometry.degreeOver_eq_degreeOver_of_isIso f (𝟙 X ≫ f).toImage
    (𝟙 X ≫ f).imageι ((𝟙 X ≫ f).toImage_imageι.trans (Category.id_comp f))] at hdeg
  have hone : (AlgebraicGeometry.degreeOver f : ℤ) = 1 :=
    Int.eq_one_of_dvd_one (Int.natCast_nonneg _) ⟨_, hdeg⟩
  exact birationalMorphism_of_degree_one f (by exact_mod_cast hone)

namespace CastelnuovoSurface

/-- A morphism from an absolutely minimal surface to a smooth projective integral surface
is an isomorphism if two actual pullback line bundles have intersection one. -/
theorem isIso_of_surfacePair_pullback_eq_one {k : Type u} [Field k] [IsAlgClosed k]
    (A : CastelnuovoSurface k) (hm : A.IsMinimal) {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k))
    (hY : IsSmoothProjectiveIntegralSurface sY) (f : A.X ⟶ Y) (hc : f ≫ sY = A.s)
    (L M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    surfacePair A.s A.surface.2.2.le ((Scheme.Modules.pullback f).obj L)
      ((Scheme.Modules.pullback f).obj M) = 1 → IsIso f := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : AlgebraicGeometry.IsProjectiveVariety k sY := hY.1
  letI : Smooth A.s := A.surface.2.1
  letI : Smooth sY := hY.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : IsIntegral Y := hY.1.toIsVariety.toIsIntegral
  letI : IsProper (f ≫ sY) := hc ▸ inferInstance
  letI : IsProper f := IsProper.of_comp f sY
  intro hp
  have hb := birationalMorphism_of_surfacePair_one A.s sY A.surface.2.2 hY.2.2 f hc L M hp
  have hnormal : MMP.Mori.IsNormalVariety k sY :=
    ⟨hY.1.toIsVariety, isNormal_of_isRegular Y (isRegular_of_smooth_over_field sY)⟩
  have hres : MMP.Mori.IsMinimalSurfaceResolution sY f := by
    refine ⟨⟨inferInstance, hb, hc ▸ (MMP.Mori.isSmoothScheme_iff A.s).mpr A.surface.2.1⟩, ?_⟩
    rintro ⟨C, _, hrat, hself⟩
    rw [hc] at hrat
    have transfer {v w : A.X ⟶ Spec (.of k)} [QuasiCompact v] [QuasiCompact w] (h : v = w) :
        MMP.Mori.IsIntersectionNumber v (Finsupp.single C 1) C.idealSheaf (-1) →
          MMP.Mori.IsIntersectionNumber w (Finsupp.single C 1) C.idealSheaf (-1) := by
      subst w
      exact id
    exact hm C ⟨hrat.1.2.1, hrat.2, transfer hc hself⟩
  have htop : MMP.Mori.smoothLocus sY = ⊤ := by
    rw [MMP.Mori.smoothLocus_eq_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
  have hi := MMP.Mori.isIso_morphismRestrict_smoothLocus_of_isMinimalSurfaceResolution
    sY f hnormal hY.2.2 hres
  rw [htop] at hi
  letI : IsIso (f ∣_ (⊤ : Y.Opens)) := hi
  have hc' : IsIso ((f ∣_ (⊤ : Y.Opens)) ≫ (⊤ : Y.Opens).ι) := by
    rw [← Scheme.topIso_hom]
    infer_instance
  rw [morphismRestrict_ι, show f ⁻¹ᵁ (⊤ : Y.Opens) = ⊤ from rfl,
    ← Scheme.topIso_hom] at hc'
  exact IsIso.of_isIso_comp_left A.X.topIso.hom f

end CastelnuovoSurface

end

end DelPezzo
