module

public import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
public import MMP.AlgebraicGeometry.MMP.BasepointFree.AdaptedResolution
import all MMP.AlgebraicGeometry.MMP.BasepointFree.AdaptedResolution

open AlgebraicGeometry CategoryTheory MMP.Mori
public noncomputable section
namespace FanoThreefolds.PanelE

attribute [local instance] MMP.Mori.isInvertible_of_isInvertibleModule

/-- Universe-zero comparison used on the complex model. Vanishing of the
original section ideal to order d at the image of a prime forces its pullback
Weil divisor to have coefficient at least d on that prime. -/
theorem threshold_order_of_original_section_ideal_schemeZero
    {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} (D : Divisor X) (cart : D.IsCartier)
    [Stacks.Ample.IsInvertibleModule X D.divisorialSheaf]
    (s : D.divisorialSubmodule ⊤) (hs : s ≠ 0)
    {b : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ (D.zeroDivisor s hs).supp}
    {P : Divisor Y} (pull : (D.zeroDivisor s hs).IsPullback f b P)
    (E : MMP.Mori.PrimeDivisor Y) (d : ℕ)
    (order : AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X D.divisorialSheaf s)
      (f E.genericPoint) ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk (f E.genericPoint)) ^ d) :
    (d : ℤ) ≤ P.coeff E := by
  classical
  let y := E.genericPoint
  let x := f y
  obtain ⟨V, hx, a, ha, eqn, ideal⟩ :=
    MMP.Mori.exists_isLocalEquation_stalk_zeroScheme_eq_span D cart s hs x
  let g := (X.presheaf.germ V x hx).hom a
  have mem : g ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ d := by
    apply order
    rw [ideal]
    exact Ideal.subset_span (Set.mem_singleton _)
  let W := pointComponent x
  have hxW : x ∈ W.1 := mem_pointComponent x
  have etaV := ((isGenericPoint_componentGenericPoint X W).specializes hxW).mem_open
    (V : X.Opens).isOpen hx
  have rat : (stalkToRationalFunctions X hxW).hom g =
      (MMP.Threefold.Resolution.sectionUnit a ha : RationalFunctions X) W := by
    rw [MMP.Threefold.Resolution.sectionUnit_apply a ha W etaV]
    exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
  have hyE : y ∈ E.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have val := MMP.Mori.valuation_toComponent_stalkMap_eq f b pull eqn hx hxW rat E hyE
  have val' : E.valuation (E.toComponent.hom (f.stalkMap y g)) = WithZero.exp (P.coeff E) := by
    rw [TopCat.Presheaf.stalkSpecializes_refl, CategoryTheory.id_apply] at val
    exact val
  let φ := (f.stalkMap y).hom
  have localMap : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).map φ ≤
      IsLocalRing.maximalIdeal E.localRing := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun z hz hu => hz (isUnit_of_map_unit φ z hu)
  have mapped := Ideal.mem_map_of_mem φ mem
  rw [Ideal.map_pow] at mapped
  have hval := MMP.Mori.ordGE_toComponent_of_mem_pow E
    ((Ideal.pow_right_mono localMap d) mapped)
  rcases hval with h0 | le
  · rw [h0, map_zero] at val'
    exact (WithZero.coe_ne_zero val'.symm).elim
  · exact WithZero.exp_le_exp.mp (le.trans_eq val')

end FanoThreefolds.PanelE
