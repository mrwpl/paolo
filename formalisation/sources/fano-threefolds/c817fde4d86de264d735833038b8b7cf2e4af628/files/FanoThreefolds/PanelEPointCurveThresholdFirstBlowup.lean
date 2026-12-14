module

public import MMP.AlgebraicGeometry.Singularities.BlowupDiscrepancy
import all MMP.AlgebraicGeometry.Singularities.BlowupDiscrepancy
public import MMP.AlgebraicGeometry.Resolution.ExceptionalDivisorPrime
public import StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleDominating

open AlgebraicGeometry CategoryTheory TopologicalSpace MMP.Mori
public noncomputable section
universe u
namespace FanoThreefolds.PanelE

/-- The actual first blowup of a smooth irreducible codimension-three centre
has an exceptional prime centred there with discrepancy two for zero boundary. -/
theorem threshold_first_blowup_codim_three
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (sX : X ⟶ Spec (.of k)) (hX : AlgebraicGeometry.IsVariety k sX) [Smooth sX]
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    (W : IrreducibleCloseds X) (cod : codimension W = 3)
    (smooth : MMP.Resolution.IsSmoothBlowup sX
      (Scheme.IdealSheafData.vanishingIdeal (⟨W, W.isClosed⟩ : Closeds X))) :
    ∃ (v : DivisorOver k sX), v.IsExceptional ∧
      v.f v.E.genericPoint = W.isIrreducible.genericPoint ∧
      IsDiscrepancy sX n K 0 v 2 := by
  classical
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨W, W.isClosed⟩ : Closeds X)
  have supp : (I.support : Set X) = W := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have irr : IsIrreducible (I.support : Set X) := supp.symm ▸ W.isIrreducible
  have eqW : (⟨I.support, irr, I.support.isClosed⟩ : IrreducibleCloseds X) = W :=
    IrreducibleCloseds.ext supp
  have codW : ((3 : ℕ) : ℕ∞) = codimension W := by
    rw [cod] <;> exact WithBot.coe_ofNat 3
  have hc : ((3 : ℕ) : ℕ∞) =
      codimension (⟨I.support, irr, I.support.isClosed⟩ : IrreducibleCloseds X) := by
    simpa only [eqW] using codW
  have one : 1 ≤ codimension (⟨I.support, irr, I.support.isClosed⟩ : IrreducibleCloseds X) := by
    rw [← hc]; norm_num
  let π := AlgebraicGeometry.blowUpToBase I
  obtain ⟨variety, sm, proj, bir, _⟩ :=
    MMP.Threefold.Resolution.isVariety_smooth_blowUpToBase_divisorOfForm_pullbackRationalPluriForms
      sX hX hK.topologicalKrullDim_eq I smooth irr hc (by decide)
  letI : IsProjective π := proj
  letI : Smooth (π ≫ sX) := sm
  letI : IsNormal (Spec (.of k)) := isNormal_spec_of_isIntegrallyClosed _
  have normal : IsNormalVariety k (π ≫ sX) := ⟨variety, AlgebraicGeometry.isNormal_of_smooth (π ≫ sX)⟩
  obtain ⟨_, E, _, _, img⟩ :=
    MMP.Resolution.isSmoothScheme_blowUp_and_exists_primeDivisor_exceptionalIdeal sX I smooth irr one
  let v : DivisorOver k sX := ⟨_, π, normal, bir, E⟩
  have generic : IsGenericPoint (π E.genericPoint) (W : Set X) := by
    change closure {π E.genericPoint} = (W : Set X)
    rw [← Set.image_singleton, π.isClosedMap.closure_image_eq_of_continuous π.continuous,
      ← AlgebraicGeometry.PrimeDivisor.support_eq_closure, img, supp]
  have topW : IsGenericPoint W.isIrreducible.genericPoint (W : Set X) :=
    W.isIrreducible.isGenericPoint_genericPoint_closure.trans W.isClosed.closure_eq
  have overW : v.f v.E.genericPoint = W.isIrreducible.genericPoint := generic.eq topW
  letI : IsSeparated (X ↘ ⊤_ Scheme) := MMP.Mori.isSeparated_toTerminal hX.toIsSeparated
  have exceptional : v.IsExceptional := (MMP.Mori.isExceptional_iff_two_le_coheight v).mpr (by
    rw [overW, ← MMP.Flips.codimension_eq_coheight_genericPoint, cod]; norm_num)
  let e := Stacks.Blowup.blowUpIso I
  have triangle : e.inv ≫ Stacks.Blowup.blowUpToBase I = v.f := by
    rw [Iso.inv_comp_eq, Stacks.Blowup.blowUpIso_hom_comp]
  have a := (MMP.Mori.isDiscrepancy_blowUp sX hX hK (0 : QDivisor X) W
    (c := 3) codW (by decide) v e.inv triangle overW).2
  exact ⟨v, exceptional, overW, by convert a using 1 <;> norm_num⟩

end FanoThreefolds.PanelE
