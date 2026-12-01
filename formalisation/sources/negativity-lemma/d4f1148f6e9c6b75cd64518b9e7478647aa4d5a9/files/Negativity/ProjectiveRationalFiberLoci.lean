import Negativity.ProjectiveCoordinatePullback
import Negativity.ProjectiveMapDominant

/-! Relating the actual glued rational map's target charts to the regular
loci of the rational function and its inverse. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The homogeneous-localization overlap element in the reciprocal chart
is exactly its affine coordinate `X₀/X₁`. -/
theorem secondProjectiveCoordinate_eq_overlapElement (k : Type u) [Field k] :
    secondProjectiveCoordinate k =
      HomogeneousLocalization.Away.isLocalizationElem
        (X_mem_one (k := k) 1) (X_mem_one (k := k) 0) := by
  simp [secondProjectiveCoordinate, HomogeneousLocalization.Away.isLocalizationElem]

theorem firstProjectiveCoordinate_eq_overlapElement (k : Type u) [Field k] :
    firstProjectiveCoordinate k =
      HomogeneousLocalization.Away.isLocalizationElem
        (X_mem_one (k := k) 0) (X_mem_one (k := k) 1) := by
  simp [firstProjectiveCoordinate, HomogeneousLocalization.Away.isLocalizationElem]

/-- A regular section is invertible at every point of its nonvanishing
open, so the inverse of its function-field value is regular there. -/
theorem basicOpen_le_inverseRegularLocus
    (C : Scheme.{u}) [IsIntegral C] {V : C.Opens} [Nonempty V]
    (r : Γ(C, V)) :
    C.basicOpen r ≤ rationalRegularLocus C (C.germToFunctionField V r)⁻¹ := by
  intro x hx
  have hxV : x ∈ V := C.basicOpen_le r hx
  have hu : IsUnit (C.presheaf.germ V x hxV r) :=
    (C.mem_basicOpen r x hxV).mp hx
  let v : (C.presheaf.stalk x)ˣ := hu.unit
  change (C.germToFunctionField V r)⁻¹ ∈ stalkRegularSubring C x
  refine ⟨(v⁻¹ : (C.presheaf.stalk x)ˣ), ?_⟩
  have hv : algebraMap (C.presheaf.stalk x) C.functionField
      (v : C.presheaf.stalk x) = C.germToFunctionField V r := by
    change algebraMap (C.presheaf.stalk x) C.functionField
      (C.presheaf.germ V x hxV r) = C.germToFunctionField V r
    exact C.algebraMap_germ_eq_germToFunctionField hxV r
  simp [hv]


/-- On the reciprocal affine chart, the other projective chart is exactly
the nonvanishing locus of its affine coordinate. -/
theorem secondAffineChartMap_preimage_firstChart
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    secondAffineChartMap X φ b ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) =
        X.basicOpen b := by
  let ev := awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp)
  change (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫
    Proj.awayι (standardGrading k) (MvPolynomial.X 1)
      (X_mem_one (k := k) 1) (by decide)) ⁻¹ᵁ
        Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) = X.basicOpen b
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  have hpre :
      Proj.awayι (standardGrading k) (MvPolynomial.X 1)
        (X_mem_one (k := k) 1) (by decide) ⁻¹ᵁ
          Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (X_mem_one (k := k) 1) (X_mem_one (k := k) 0)) := by
    exact Proj.awayι_preimage_basicOpen (𝒜 := standardGrading k)
      (f := MvPolynomial.X 1) (g := MvPolynomial.X 0)
      (X_mem_one (k := k) 1) (by decide)
      (X_mem_one (k := k) 0) (by decide)
  rw [hpre]
  rw [SpecMap_preimage_basicOpen, Scheme.toSpecΓ_preimage_basicOpen]
  rw [← secondProjectiveCoordinate_eq_overlapElement k]
  change X.basicOpen
    ((awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp))
      (secondProjectiveCoordinate k)) = X.basicOpen b
  unfold secondProjectiveCoordinate
  rw [awayCoordinateEvalAt_mk]
  simp [reverseChartCoordinateMap]

/-- In the first affine chart, the other projective chart is the
nonvanishing locus of the defining coordinate section. -/
theorem firstOverlapAffineMap_preimage_secondChart
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    firstOverlapAffineMap X φ a ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) =
        X.basicOpen a := by
  let ev := awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)
  change (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫
    Proj.awayι (standardGrading k) (MvPolynomial.X 0)
      (X_mem_one (k := k) 0) (by decide)) ⁻¹ᵁ
        Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) = X.basicOpen a
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  have hpre :
      Proj.awayι (standardGrading k) (MvPolynomial.X 0)
        (X_mem_one (k := k) 0) (by decide) ⁻¹ᵁ
          Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (X_mem_one (k := k) 0) (X_mem_one (k := k) 1)) := by
    exact Proj.awayι_preimage_basicOpen (𝒜 := standardGrading k)
      (f := MvPolynomial.X 0) (g := MvPolynomial.X 1)
      (X_mem_one (k := k) 0) (by decide)
      (X_mem_one (k := k) 1) (by decide)
  rw [hpre, SpecMap_preimage_basicOpen, Scheme.toSpecΓ_preimage_basicOpen]
  rw [← firstProjectiveCoordinate_eq_overlapElement k]
  change X.basicOpen
    ((awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp))
      (firstProjectiveCoordinate k)) = X.basicOpen a
  rw [firstProjectiveCoordinateEval_section]

/-- Wherever `h` is regular, the glued projective map lands in its first
standard affine chart. -/
theorem rationalRegularLocus_le_projectiveFirstChart_preimage
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    rationalRegularLocus C h ≤
      (rationalFunctionProjectiveMap C hC hnormal sC h hh) ⁻¹ᵁ
        Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) := by
  let U := rationalRegularLocus C h
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  have hpre : U.ι ⁻¹ᵁ (f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage,
      rationalFunctionProjectiveMap_restrict_first C hC hnormal sC h hh]
    exact firstOverlapAffineMap_preimage_firstChart _ _ _
  intro x hx
  have hx' : (⟨x, hx⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ (f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)) := by
    rw [hpre]
    trivial
  exact hx'

/-- Wherever `h⁻¹` is regular, the glued projective map lands in its second
standard affine chart. -/
theorem inverseRegularLocus_le_projectiveSecondChart_preimage
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    rationalRegularLocus C h⁻¹ ≤
      (rationalFunctionProjectiveMap C hC hnormal sC h hh) ⁻¹ᵁ
        Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) := by
  let V := rationalRegularLocus C h⁻¹
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  have hpre : V.ι ⁻¹ᵁ (f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage,
      rationalFunctionProjectiveMap_restrict_second C hC hnormal sC h hh]
    exact secondAffineChartMap_preimage_secondChart _ _ _
  intro x hx
  have hx' : (⟨x, hx⟩ : V.toScheme) ∈ V.ι ⁻¹ᵁ (f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)) := by
    rw [hpre]
    trivial
  exact hx'

/-- The first affine chart preimage of the actual glued map is exactly
the maximal locus where the rational function is regular. -/
theorem rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    (rationalFunctionProjectiveMap C hC hnormal sC h hh) ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) =
        rationalRegularLocus C h := by
  let U := rationalRegularLocus C h
  let V := rationalRegularLocus C h⁻¹
  let r : Γ(C, V) := rationalRegularSection C h⁻¹
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  apply le_antisymm
  · intro x hx
    have hcover : U ⊔ V = ⊤ := rationalRegularLocus_sup_inv_eq_top C hC hnormal h
    have hxUV : x ∈ U ∨ x ∈ V := by
      have hxTop : x ∈ U ⊔ V := by rw [hcover]; trivial
      simpa using hxTop
    rcases hxUV with hxU | hxV
    · exact hxU
    have hpreV : V.ι ⁻¹ᵁ (f ⁻¹ᵁ
        Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)) =
          V.toScheme.basicOpen (V.topIso.inv r) := by
      rw [← Scheme.Hom.comp_preimage,
        rationalFunctionProjectiveMap_restrict_second C hC hnormal sC h hh]
      exact secondAffineChartMap_preimage_firstChart _ _ _
    have hxVBasic : (⟨x, hxV⟩ : V.toScheme) ∈
        V.toScheme.basicOpen (V.topIso.inv r) := by
      rw [← hpreV]
      exact hx
    have hxBasic : x ∈ C.basicOpen r := by
      rw [← V.ι_image_basicOpen_topIso_inv r]
      exact ⟨⟨x, hxV⟩, hxVBasic, rfl⟩
    haveI : Nonempty V := ⟨⟨genericPoint C,
      genericPoint_mem_rationalRegularLocus C h⁻¹⟩⟩
    have hval : C.germToFunctionField V r = h⁻¹ :=
      rationalRegularSection_value C h⁻¹
    have hreg := (basicOpen_le_inverseRegularLocus C r) hxBasic
    simpa [hval] using hreg
  · exact rationalRegularLocus_le_projectiveFirstChart_preimage
      C hC hnormal sC h hh

/-- The second affine chart preimage of the actual glued map is exactly
the maximal locus where the reciprocal rational function is regular. -/
theorem rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    (rationalFunctionProjectiveMap C hC hnormal sC h hh) ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) =
        rationalRegularLocus C h⁻¹ := by
  let U := rationalRegularLocus C h
  let V := rationalRegularLocus C h⁻¹
  let r : Γ(C, U) := rationalRegularSection C h
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  apply le_antisymm
  · intro x hx
    have hcover : U ⊔ V = ⊤ := rationalRegularLocus_sup_inv_eq_top C hC hnormal h
    have hxUV : x ∈ U ∨ x ∈ V := by
      have hxTop : x ∈ U ⊔ V := by rw [hcover]; trivial
      simpa using hxTop
    rcases hxUV with hxU | hxV
    · have hpreU : U.ι ⁻¹ᵁ (f ⁻¹ᵁ
          Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)) =
            U.toScheme.basicOpen (U.topIso.inv r) := by
        rw [← Scheme.Hom.comp_preimage,
          rationalFunctionProjectiveMap_restrict_first C hC hnormal sC h hh]
        exact firstOverlapAffineMap_preimage_secondChart _ _ _
      have hxUBasic : (⟨x, hxU⟩ : U.toScheme) ∈
          U.toScheme.basicOpen (U.topIso.inv r) := by
        rw [← hpreU]
        exact hx
      have hxBasic : x ∈ C.basicOpen r := by
        rw [← U.ι_image_basicOpen_topIso_inv r]
        exact ⟨⟨x, hxU⟩, hxUBasic, rfl⟩
      haveI : Nonempty U := ⟨⟨genericPoint C,
        genericPoint_mem_rationalRegularLocus C h⟩⟩
      have hval : C.germToFunctionField U r = h :=
        rationalRegularSection_value C h
      have hreg := (basicOpen_le_inverseRegularLocus C r) hxBasic
      simpa [hval] using hreg
    · exact hxV
  · exact inverseRegularLocus_le_projectiveSecondChart_preimage
      C hC hnormal sC h hh

end Negativity
