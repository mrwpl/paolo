import FanoThreefolds.IntrinsicFixedDivisors
import MMP.AlgebraicGeometry.Resolution.OrderAlongExceptional
import MMP.AlgebraicGeometry.Resolution.DisjoiningCenter
import MMP.AlgebraicGeometry.Resolution.DivisorialPart

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing MMP.Resolution

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

/-- Sectionwise vanishing to order d is precisely the order bound for the
actual complete base ideal of an invertible sheaf. -/
theorem completeBase_order_iff_section_germs {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (x : X) (d : ℕ) :
    (d : ℕ∞) ≤ multAt (fixedCompleteBaseIdeal H) x ↔
      ∀ a : Γ(H, ⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X H a) x ≤
        maximalIdeal (X.presheaf.stalk x) ^ d := by
  unfold multAt
  rw [natCast_le_idealOrder_iff', fixedCompleteBaseIdeal, stalk_iSup, iSup_le_iff]

/-- The valuation of the first exceptional prime at a smooth point of the
centre's generic locus sees the vanishing of the original sections. The scheme
map j may be the open immersion where a singular integral centre is smooth. -/
theorem completeBase_exceptional_order_of_original_germs
    {k : Type u} [Field k] {X U : Scheme.{u}} (j : U ⟶ X)
    (sU : U ⟶ Spec (.of k)) (W : U.IdealSheafData)
    (hW : IsSmoothBlowup sU W) (irr : IsIrreducible (W.support : Set U))
    (codim : 1 ≤ codimension (⟨W.support, irr, W.support.isClosed⟩ : IrreducibleCloseds U))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (d : ℕ)
    (germs : ∀ a : Γ(H, ⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X H a)
      (j irr.genericPoint) ≤ maximalIdeal (X.presheaf.stalk (j irr.genericPoint)) ^ d) :
    (d : ℕ∞) ≤ orderAlong (((fixedCompleteBaseIdeal H).comap j).comap (AlgebraicGeometry.blowUpToBase W))
      (isIrreducible_support_exceptionalPrimeDivisor sU W hW irr codim) := by
  rw [orderAlong_comap_blowUpToBase_eq sU W hW irr codim]
  let η := irr.genericPoint
  let I := fixedCompleteBaseIdeal H
  have src : AlgebraicGeometry.IdealSheafData.stalk I (j η) ≤
      maximalIdeal (X.presheaf.stalk (j η)) ^ d :=
    (natCast_le_idealOrder_iff' _ d).1 ((completeBase_order_iff_section_germs H (j η) d).2 germs)
  change (d : ℕ∞) ≤ idealOrder (AlgebraicGeometry.IdealSheafData.stalk (I.comap j) η)
  apply (natCast_le_idealOrder_iff' _ d).2
  rw [AlgebraicGeometry.IdealSheafData.stalk_comap]
  let φ := (j.stalkMap η).hom
  calc
    (AlgebraicGeometry.IdealSheafData.stalk I (j η)).map φ ≤
        (maximalIdeal (X.presheaf.stalk (j η)) ^ d).map φ := Ideal.map_mono src
    _ = ((maximalIdeal (X.presheaf.stalk (j η))).map φ) ^ d := Ideal.map_pow _ _ _
    _ ≤ maximalIdeal (U.presheaf.stalk η) ^ d := by
      apply Ideal.pow_right_mono _ d
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact fun ha' => ha (isUnit_of_map_unit φ a ha')

end FanoThreefolds.PanelE
