import FanoThreefolds.PanelEPointResiduals
import FanoThreefolds.PanelEPointCanonicalPresentation
import StacksFrontier.AlgebraicGeometry.Properties.Dimension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section
namespace FanoThreefolds.PanelE
universe u
attribute [local instance] recognitionDivisorInvertible

/-- An isomorphism of invertible sheaves identifies their complete base ideals,
including the scheme multiplicities. -/
theorem pointBase_fixedIdeal_of_iso {X : Scheme.{u}} (L N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule X N] (e : L ≅ N) :
    fixedCompleteBaseIdeal L = fixedCompleteBaseIdeal N := by
  apply le_antisymm
  · refine iSup_le fun a => ?_
    exact (zeroScheme_eq_of_iso e (rfl : e.hom.app ⊤ a = _)).le.trans (le_iSup (zeroScheme X N) _)
  · refine iSup_le fun a => ?_
    exact (zeroScheme_eq_of_iso e.symm (rfl : e.inv.app ⊤ a = _)).le.trans (le_iSup (zeroScheme X L) _)

/-- The two complete ideals, their actual dimensions and the power conditions at
a specified point agree across an isomorphism carrying one polarization to the other. -/
theorem pointBase_transport_polarization {X Y : Scheme.{u}} (f : X ≅ Y)
    (A : Y.Modules) (B : X.Modules) [Stacks.Ample.IsInvertibleModule Y A] [Stacks.Ample.IsInvertibleModule X B]
    (e : (Scheme.Modules.pullback f.hom).obj A ≅ B) :
    fixedCompleteBaseIdeal B = (fixedCompleteBaseIdeal A).comap f.hom ∧
    topologicalKrullDim (fixedCompleteBaseIdeal B).subscheme =
      topologicalKrullDim (fixedCompleteBaseIdeal A).subscheme ∧
    ∀ (x : X) (n : ℕ),
      AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal B) x ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk x)^n ↔
      AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) (f.hom x) ≤
        IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.hom x))^n := by
  let L := (Scheme.Modules.pullback f.hom).obj A
  letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj f.hom A
  have h := (pointBase_fixedIdeal_of_iso L B e).symm.trans (fixedCompleteBaseIdeal_pullback_eq f.hom A)
  let J := fixedCompleteBaseIdeal A
  let iso := J.comapIso f.hom ≪≫ asIso (pullback.snd f.hom J.subschemeι)
  refine ⟨h,?_,?_⟩
  · rw [h]
    exact iso.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _
  · intro x n
    letI : IsIso (f.hom.stalkMap x) := ((isIso_iff_isIso_stalkMap f.hom).1 f.isIso_hom).2 x
    let map := (f.hom.stalkMap x).hom
    let equiv := (asIso (f.hom.stalkMap x)).commRingCatIsoToRingEquiv
    have onto : Function.Surjective map := equiv.surjective
    rw [h, AlgebraicGeometry.stalk_comap]
    have maxmap := IsLocalRing.map_maximalIdeal_of_surjective map onto
    rw [← maxmap,← Ideal.map_pow]
    have bij : Function.Bijective map := equiv.bijective
    rw [Ideal.map_le_iff_le_comap]
    change AlgebraicGeometry.IdealSheafData.stalk J (f.hom x) ≤
      Ideal.comap map (Ideal.map map (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.hom x))^n)) ↔ _
    rw [Ideal.comap_map_of_bijective map bij]

end FanoThreefolds.PanelE
