import DelPezzo.PointBlowdownProposal
import DelPezzo.RationalityReduction
import DelPezzo.ContractionIso
import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical
import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreSectionToolkit
import StacksFrontier.AlgebraicGeometry.Blowup.StructureSheafPushforward
import StacksFrontier.AlgebraicGeometry.InvertiblePushforwardPullback
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Additivity

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open MMP.Mori MMP.Threefold.Resolution

universe u

namespace DelPezzo

/-- Global bicanonical sections pull back along an isomorphism over the field:
the two pullback factors are identified using relative two-forms. -/
theorem bicanonicalSections_descend_of_iso
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    (e : X ≅ Y) (he : e.hom ≫ sY = sX)
    (hX : Subsingleton ((bicanonicalBundle sX).val.obj (op (⊤ : X.Opens)))) :
    Subsingleton ((bicanonicalBundle sY).val.obj (op (⊤ : Y.Opens))) := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf
  let P := (Scheme.Modules.pullback e.hom).obj (canonicalBundle sY)
  let ω := canonicalBundle_isoPullback sX sY e he
  have square : (Scheme.Modules.pullback e.hom).obj (bicanonicalBundle sY) ≅
      bicanonicalBundle sX :=
    AlgebraicGeometry.pullbackTensorObjIso e.hom (canonicalBundle sY) (canonicalBundle sY) ≪≫
      (T.obj P).mapIso ω ≪≫ (T.mapIso ω).app (canonicalBundle sX)
  letI : Subsingleton Γ((Scheme.Modules.pullback e.hom).obj (bicanonicalBundle sY), ⊤) :=
    (sections_subsingleton_iff_of_iso square).2 hX
  exact (Stacks.AmpleFibreNeighbourhood.injective_pullbackGlobalSections_of_isIso
    e.hom (bicanonicalBundle sY)).subsingleton

/-- For a smooth projective point blowdown, sections of twice a canonical
divisor on the target pull back and then include into sections of twice
the canonical divisor on its blowup. -/
theorem pointBlowdownBicanonicalDescent_proved : PointBlowdownBicanonicalDescent.{u} := by
  intro k _ _ _ X Y sX sY _hX hY D π hπ hvX
  letI : AlgebraicGeometry.IsProjectiveVariety k sY := hY.1
  letI varY : MMP.Mori.IsVariety k sY := ((MMP.Mori.isProjectiveVariety_iff k sY).1 hY.1).1
  letI : Smooth sY := hY.2.1
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field sY)
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  letI : IsNoetherian Y := {}
  obtain ⟨hcomm, _, _, _, y, hy, _, _, ⟨e, he, _⟩, _⟩ := hπ
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds Y)
  let b := blowUpToBase I
  let sB := b ≫ sY
  obtain ⟨varB, smB, _, projB, _, _, F, hF, _, _⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve sY varY hY.2.2 hy
  letI : MMP.Mori.IsVariety k sB := varB
  letI : Smooth sB := smB
  letI : IsProjective b := projB
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian sB
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field sB)
  letI : CompactSpace (blowUp I) := compactSpace_blowUp_singleton varY hY.2.2 hy
  have heK : e.hom ≫ sB = sX := by rw [← Category.assoc, he, hcomm]
  have hvB := bicanonicalSections_descend_of_iso sX sB e heK hvX

  have smoothY := (MMP.Mori.isSmoothScheme_iff sY).2 hY.2.1
  have smoothB := (MMP.Mori.isSmoothScheme_iff sB).2 smB
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor_of_isSmoothScheme sY smoothY hY.2.2
  have cartK := MMP.Fourfold.isCartier_of_isSmoothScheme smoothY K
  have hsupp := blowUpToBase_componentGenericPoint_notMem_supp varY hY.2.2 hy K
  let B : Divisor (blowUp I) := Divisor.pullback (f := b) K cartK hsupp
  let E : Divisor (blowUp I) := Finsupp.single F 1
  have hcan : (B + E).IsCanonicalDivisor sB 2 :=
    isCanonicalDivisor_pullback_add_single_blowUp_singleton varY smoothY hY.2.2 hy hF hK
  letI : Subsingleton (((2 : ℤ) • (B + E)).divisorialSubmodule ⊤) :=
    (bicanonical_sections_iff_twice_canonical sB smoothB (B + E) hcan
      (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme smoothB _)).1 hvB
  have hle : B ≤ B + E := le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hle₂ : (2 : ℤ) • B ≤ (2 : ℤ) • (B + E) := by
    simpa only [two_smul] using add_le_add hle hle
  have hv₂ : Subsingleton (((2 : ℤ) • B).divisorialSubmodule ⊤) :=
    (Submodule.inclusion_injective (Divisor.divisorialSubmodule_mono hle₂ ⊤)).subsingleton

  let L := ((2 : ℤ) • K).divisorialSheaf
  have hp : K.IsPullback b hsupp B := Divisor.isPullback_pullback cartK hsupp
  have hp₂ := Divisor.IsPullback.zsmul cartK hp 2
    (blowUpToBase_componentGenericPoint_notMem_supp varY hY.2.2 hy ((2 : ℤ) • K))
  have e₂ : ((2 : ℤ) • B).divisorialSheaf ≅ (Scheme.Modules.pullback b).obj L :=
    hp₂.divisorialSheafIso (hBc := cartK.zsmul 2)
  letI : Stacks.Ample.IsInvertibleModule Y L := (cartK.zsmul 2).isInvertibleModule_divisorialSheaf
  letI : IsIso b.c := isIso_c_blowUpToBase_vanishingIdeal_singleton
    (isRegular_of_smooth_over_field sY) hY.2.2 y hy
  letI := Scheme.Modules.isIso_unit_app_of_isIso_c b L
  apply (bicanonical_sections_iff_twice_canonical sY smoothY K hK cartK).2
  apply (sections_subsingleton_iff_of_iso
    (asIso ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app L))).2
  exact (sections_subsingleton_iff_of_iso e₂).1 hv₂

end DelPezzo
