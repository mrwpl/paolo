module

public import MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerNonvanishing
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerNonvanishing

open AlgebraicGeometry CategoryTheory MMP.Mori
open MMP.FourfoldProofs.Km3aBpfNonvanishingOnDivisorProof

public noncomputable section
namespace FanoThreefolds.PanelE

/-- The very prime chosen by the dimension-four tie is a smooth projective
threefold. Its canonical divisor and the restricted representative are supplied
on that same closed subscheme. -/
theorem singleTie_component_geometry
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)}
    [QuasiCompact sX] {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Y ⟶ X} {K D : Divisor X} {l : ℕ} {F : Fin l → MMP.Mori.PrimeDivisor Y}
    {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} {j : Fin l} {c : ℚ}
    (h : IsBasepointFreeTieBreaker sX 4 K 0 D 1 1 f F aj pj rj j c) (P : Divisor Y) :
    let S := (F j).idealSheaf.subscheme
    let ι := (F j).idealSheaf.subschemeι
    let q := ι ≫ f ≫ sX
    ∃ (_ : IsLocallyNoetherian S) (_ : IsNormal S) (_ : CompactSpace S),
      IsIntegral S ∧ AlgebraicGeometry.IsProjectiveVariety k q ∧ IsSmoothScheme q ∧
      topologicalKrullDim S = 3 ∧ ∃ KS U : Divisor S, KS.IsCanonicalDivisor q 3 ∧
      Nonempty (U.divisorialSheaf ≅ (Scheme.Modules.pullback ι).obj P.divisorialSheaf) := by
  classical
  let ι := (F j).idealSheaf.subschemeι
  letI hPY : AlgebraicGeometry.IsProjectiveVariety k (f ≫ sX) := h.isProjectiveVariety
  letI : AlgebraicGeometry.IsProperVariety k sX := h.isProperVariety
  letI : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (k := k) (f := f ≫ sX)
  letI : AlgebraicGeometry.IsVariety k (f ≫ sX) := hPY.toIsVariety
  have sm := h.isLogResolution.isSmoothScheme
  letI : Smooth (f ≫ sX) := (isSmoothScheme_iff _).mp sm
  have dimY : topologicalKrullDim Y = (4 : ℕ) :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX)
      h.isLogResolution.isBirationalMorphism).symm.trans h.isKltPair.1.2.1.1
  have smooth : IsSmoothScheme (ι ≫ f ≫ sX) :=
    h.isSNC.1 (F j) (mem_support_sum_single_one h.injective j)
  letI : IsIntegral (F j).idealSheaf.subscheme := (F j).integral
  letI : Smooth (ι ≫ f ≫ sX) := (isSmoothScheme_iff _).mp smooth
  letI : AlgebraicGeometry.IsVariety k (ι ≫ f ≫ sX) := ⟨⟩
  letI : AlgebraicGeometry.IsSmoothVariety k (ι ≫ f ≫ sX) := ⟨⟩
  letI : CompactSpace (F j).idealSheaf.subscheme := QuasiCompact.compactSpace_of_compactSpace ι
  letI : IsLocallyNoetherian (F j).idealSheaf.subscheme := LocallyOfFiniteType.isLocallyNoetherian (ι ≫ f ≫ sX)
  letI : IsNormal (F j).idealSheaf.subscheme := isNormal_of_smooth_over_field (ι ≫ f ≫ sX)
  have proj : AlgebraicGeometry.IsProjectiveVariety k (ι ≫ f ≫ sX) :=
    (AlgebraicGeometry.isProjectiveVariety_iff_isProjectiveMorphism k _).mpr
      ((MMP.isProjectiveMorphism_of_isClosedImmersion ι).comp hPY.isProjective)
  obtain ⟨d, dimS, hd⟩ := exists_topologicalKrullDim_subscheme_eq (f ≫ sX) (F j) dimY
  have d3 : d = 3 := by omega
  have actual : topologicalKrullDim (F j).idealSheaf.subscheme = 3 := by simpa [d3] using dimS
  obtain ⟨KS, can⟩ := exists_isCanonicalDivisor_of_isSmoothScheme (ι ≫ f ≫ sX) smooth (n := 3)
    (by simpa using actual)
  letI := (MMP.Fourfold.isCartier_of_isSmoothScheme sm P).isInvertibleModule_divisorialSheaf
  obtain ⟨U, eu⟩ := exists_nonempty_divisorialSheaf_iso_pullback (ι ≫ f ≫ sX) ι P.divisorialSheaf
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, proj, smooth, actual, KS, U, can, eu⟩

end FanoThreefolds.PanelE
