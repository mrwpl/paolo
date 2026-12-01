import Negativity.ProjectiveAffineNaturality

/-! Gluing two genuine projective-line affine-chart maps across their overlap. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

/-- Equality of morphisms on the open intersection gives the compatibility
condition used by `OpenCover.glueMorphisms`. -/
theorem compatible_on_pullback_of_inf {C Y : Scheme.{u}}
    (U V : C.Opens) (fU : U.toScheme ⟶ Y) (fV : V.toScheme ⟶ Y)
    (h : C.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ fU =
      C.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ fV) :
    pullback.fst U.ι V.ι ≫ fU = pullback.snd U.ι V.ι ≫ fV := by
  let P := isPullback_opens_inf U V
  rw [← cancel_epi P.isoPullback.hom]
  simpa only [Category.assoc, IsPullback.isoPullback_hom_fst_assoc,
    IsPullback.isoPullback_hom_snd_assoc] using h

theorem compatible_on_pullback_swap {C Y : Scheme.{u}}
    (U V : C.Opens) (fU : U.toScheme ⟶ Y) (fV : V.toScheme ⟶ Y)
    (h : pullback.fst U.ι V.ι ≫ fU = pullback.snd U.ι V.ι ≫ fV) :
    pullback.fst V.ι U.ι ≫ fV = pullback.snd V.ι U.ι ≫ fU := by
  rw [← cancel_epi (pullbackSymmetry U.ι V.ι).hom]
  simpa only [← Category.assoc, pullbackSymmetry_hom_comp_fst,
    pullbackSymmetry_hom_comp_snd] using h.symm

/-- Direct projective affine-chart maps agree on an intersection whenever
their base-field maps agree and their coordinates are reciprocal there. -/
theorem affineCharts_compatible_on_pullback {k : Type u} [Field k]
    {C : Scheme.{u}} (U V : C.Opens)
    (φU : k →+* Γ(U.toScheme, ⊤)) (a : Γ(U.toScheme, ⊤))
    (φV : k →+* Γ(V.toScheme, ⊤)) (b : Γ(V.toScheme, ⊤))
    (hφ : (C.homOfLE (inf_le_left : U ⊓ V ≤ U)).appTop.hom.comp φU =
      (C.homOfLE (inf_le_right : U ⊓ V ≤ V)).appTop.hom.comp φV)
    (hab : (C.homOfLE (inf_le_left : U ⊓ V ≤ U)).appTop a *
      (C.homOfLE (inf_le_right : U ⊓ V ≤ V)).appTop b = 1) :
    pullback.fst U.ι V.ι ≫ firstOverlapAffineMap U.toScheme φU a =
      pullback.snd U.ι V.ι ≫ secondAffineChartMap V.toScheme φV b := by
  apply compatible_on_pullback_of_inf U V
  rw [firstAffineChartMap_naturality, secondAffineChartMap_naturality, hφ]
  exact firstAffineChartMap_eq_second (U ⊓ V).toScheme _ _ _ hab

/-- Morphisms on two open subsets that cover a scheme glue when their
pullback restrictions agree in both orders. -/
def glueTwoOpenMaps {C Y : Scheme.{u}} (U V : C.Opens)
    (hcover : U ⊔ V = ⊤) (fU : U.toScheme ⟶ Y) (fV : V.toScheme ⟶ Y)
    (hUV : pullback.fst U.ι V.ι ≫ fU = pullback.snd U.ι V.ι ≫ fV)
    (hVU : pullback.fst V.ι U.ι ≫ fV = pullback.snd V.ι U.ι ≫ fU) :
    C ⟶ Y := by
  let Ω : Bool → C.Opens := fun i => if i then U else V
  have hΩ : TopologicalSpace.IsOpenCover Ω := by
    simpa [TopologicalSpace.IsOpenCover, Ω, iSup_bool_eq] using hcover
  let 𝒰 := C.openCoverOfIsOpenCover Ω hΩ
  let F : ∀ i : Bool, 𝒰.X i ⟶ Y := fun i => by
    cases i
    · exact fV
    · exact fU
  apply 𝒰.glueMorphisms F
  intro i j
  cases i <;> cases j
  · change pullback.fst V.ι V.ι ≫ fV = pullback.snd V.ι V.ι ≫ fV
    congr 1
    exact (cancel_mono V.ι).mp (show pullback.fst V.ι V.ι ≫ V.ι =
      pullback.snd V.ι V.ι ≫ V.ι from pullback.condition)
  · change pullback.fst V.ι U.ι ≫ fV = pullback.snd V.ι U.ι ≫ fU
    exact hVU
  · change pullback.fst U.ι V.ι ≫ fU = pullback.snd U.ι V.ι ≫ fV
    exact hUV
  · change pullback.fst U.ι U.ι ≫ fU = pullback.snd U.ι U.ι ≫ fU
    congr 1
    exact (cancel_mono U.ι).mp (show pullback.fst U.ι U.ι ≫ U.ι =
      pullback.snd U.ι U.ι ≫ U.ι from pullback.condition)

theorem glueTwoOpenMaps_restrict_left {C Y : Scheme.{u}} (U V : C.Opens)
    (hcover : U ⊔ V = ⊤) (fU : U.toScheme ⟶ Y) (fV : V.toScheme ⟶ Y)
    (hUV : pullback.fst U.ι V.ι ≫ fU = pullback.snd U.ι V.ι ≫ fV)
    (hVU : pullback.fst V.ι U.ι ≫ fV = pullback.snd V.ι U.ι ≫ fU) :
    U.ι ≫ glueTwoOpenMaps U V hcover fU fV hUV hVU = fU := by
  unfold glueTwoOpenMaps
  exact (C.openCoverOfIsOpenCover _ _).ι_glueMorphisms _ _ true

theorem glueTwoOpenMaps_restrict_right {C Y : Scheme.{u}} (U V : C.Opens)
    (hcover : U ⊔ V = ⊤) (fU : U.toScheme ⟶ Y) (fV : V.toScheme ⟶ Y)
    (hUV : pullback.fst U.ι V.ι ≫ fU = pullback.snd U.ι V.ι ≫ fV)
    (hVU : pullback.fst V.ι U.ι ≫ fV = pullback.snd V.ι U.ι ≫ fU) :
    V.ι ≫ glueTwoOpenMaps U V hcover fU fV hUV hVU = fV := by
  unfold glueTwoOpenMaps
  exact (C.openCoverOfIsOpenCover _ _).ι_glueMorphisms _ _ false

/-- The actual `[1:h]` and `[h⁻¹:1]` chart maps satisfy the gluing
compatibility condition on their common rational-regular locus. -/
theorem rationalAffineCharts_compatible {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] (sC : C ⟶ Spec (.of k))
    (h : C.functionField) (hh : h ≠ 0) :
    let U := rationalRegularLocus C h
    let V := rationalRegularLocus C h⁻¹
    pullback.fst U.ι V.ι ≫ firstOverlapAffineMap U.toScheme
        (baseRingHomOnOpen sC U) (U.topIso.inv (rationalRegularSection C h)) =
      pullback.snd U.ι V.ι ≫ secondAffineChartMap V.toScheme
        (baseRingHomOnOpen sC V) (V.topIso.inv (rationalRegularSection C h⁻¹)) := by
  let U := rationalRegularLocus C h
  let V := rationalRegularLocus C h⁻¹
  apply affineCharts_compatible_on_pullback U V
  · rw [baseRingHomOnOpen_homOfLE sC (inf_le_left : U ⊓ V ≤ U),
      baseRingHomOnOpen_homOfLE sC (inf_le_right : U ⊓ V ≤ V)]
  · rw [homOfLE_appTop_topIso_inv, homOfLE_appTop_topIso_inv]
    exact rationalChartCoordinates_mul_eq_one C h hh

/-- The rational function `h` on a normal Noetherian integral curve defines
an honest morphism to the projective line by gluing its two affine charts. -/
def rationalFunctionProjectiveMap {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    C ⟶ projectiveLine k := by
  let U := rationalRegularLocus C h
  let V := rationalRegularLocus C h⁻¹
  let fU := firstOverlapAffineMap U.toScheme
    (baseRingHomOnOpen sC U) (U.topIso.inv (rationalRegularSection C h))
  let fV := secondAffineChartMap V.toScheme
    (baseRingHomOnOpen sC V) (V.topIso.inv (rationalRegularSection C h⁻¹))
  have hUV : pullback.fst U.ι V.ι ≫ fU = pullback.snd U.ι V.ι ≫ fV :=
    rationalAffineCharts_compatible C sC h hh
  exact glueTwoOpenMaps U V
    (rationalRegularLocus_sup_inv_eq_top C hC hnormal h)
    fU fV hUV (compatible_on_pullback_swap U V fU fV hUV)

theorem rationalFunctionProjectiveMap_restrict_first {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    (rationalRegularLocus C h).ι ≫
      rationalFunctionProjectiveMap C hC hnormal sC h hh =
      firstOverlapAffineMap (rationalRegularLocus C h).toScheme
        (baseRingHomOnOpen sC (rationalRegularLocus C h))
        ((rationalRegularLocus C h).topIso.inv (rationalRegularSection C h)) := by
  unfold rationalFunctionProjectiveMap
  exact glueTwoOpenMaps_restrict_left _ _ _ _ _ _ _

theorem rationalFunctionProjectiveMap_restrict_second {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    (rationalRegularLocus C h⁻¹).ι ≫
      rationalFunctionProjectiveMap C hC hnormal sC h hh =
      secondAffineChartMap (rationalRegularLocus C h⁻¹).toScheme
        (baseRingHomOnOpen sC (rationalRegularLocus C h⁻¹))
        ((rationalRegularLocus C h⁻¹).topIso.inv (rationalRegularSection C h⁻¹)) := by
  unfold rationalFunctionProjectiveMap
  exact glueTwoOpenMaps_restrict_right _ _ _ _ _ _ _

/-- The standard properness step for a map from a proper curve to `P¹ₖ`,
once the map is verified to respect the base-field structure morphisms. -/
theorem isProper_of_map_over_projectiveLine {k : Type u} [Field k]
    {C : Scheme.{u}} (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (f : C ⟶ projectiveLine k)
    (h : f ≫ projectiveLineStructureMap k = sC) : IsProper f := by
  have : IsProper (f ≫ projectiveLineStructureMap k) := h ▸ inferInstance
  exact IsProper.of_comp f (projectiveLineStructureMap k)

end Negativity
