import DelPezzo.QuadricToPlaneProposal
import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic

open CategoryTheory AlgebraicGeometry

universe u

namespace DelPezzo

/-- A plane morphism identified over the target with the blowup at the two ordinary
centres is an isomorphism over their explicit open complement. -/
theorem isIso_restrict_compl_quadricPair_of_blowupIso {X Y : Scheme.{u}} (φ : X ⟶ Y)
    (a b : Y) (ha : IsClosed ({a} : Set Y)) (hb : IsClosed ({b} : Set Y))
    (e : X ≅ blowUp (quadricPairIdeal a b ha hb))
    (he : e.hom ≫ blowUpToBase (quadricPairIdeal a b ha hb) = φ) :
    IsIso (φ ∣_ (⟨(({a} : Set Y) ∪ {b})ᶜ, (ha.union hb).isOpen_compl⟩ : Y.Opens)) := by
  let I := quadricPairIdeal a b ha hb
  let U : Y.Opens := ⟨(({a} : Set Y) ∪ {b})ᶜ, (ha.union hb).isOpen_compl⟩
  have hs : (I.support : Set Y) = ({a} : Set Y) ∪ {b} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hU : (⟨(I.support : Set Y)ᶜ, I.support.isClosed.isOpen_compl⟩ : Y.Opens) = U :=
    SetLike.coe_injective (congrArg (fun T : Set Y => Tᶜ) hs)
  have hbU : IsIso (blowUpToBase I ∣_ U) := hU ▸ isIso_blowUp_restrict_compl_support I
  have heU : IsIso (e.hom ∣_ (blowUpToBase I ⁻¹ᵁ U)) := inferInstance
  subst φ
  change IsIso ((e.hom ≫ blowUpToBase I) ∣_ U)
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' heU hbU

end DelPezzo
