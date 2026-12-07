module

public import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC

open AlgebraicGeometry CategoryTheory MMP.Mori
public noncomputable section
universe u
namespace FanoThreefolds.PanelE

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [CompactSpace X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

private theorem threshold_subtract_mem (H R : Divisor Y) (t : H.divisorialSubmodule ⊤)
    (ht : t ≠ 0) (hr : R ≤ H.zeroDivisor t ht) :
    t.1 ∈ (H - R).divisorialSubmodule ⊤ := by
  let φ := (Divisor.isUnit_sectionToRationalFunctions ht).unit
  intro E _
  have h := hr E
  change R E ≤ (principalDivisor φ).coeff E + H E at h
  rw [coeff_principalDivisor] at h
  have val : (φ : RationalFunctions Y) E.component = t.1 ⟨E.component, trivial⟩ := rfl
  apply Or.inr
  change WithZero.exp (-(H E - R E)) ≤ E.valuation (t.1 ⟨E.component, trivial⟩)
  exact ((WithZero.exp_le_exp.mpr (show -(H E - R E) ≤ E.ord φ by omega)).trans_eq
    (E.valuation_component φ).symm).trans_eq (congrArg E.valuation val)

variable (f : Y ⟶ X) [IsDominant f] {D : Divisor X} (cart : D.IsCartier)
  {safe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ D.supp}
  {H : Divisor Y} (pulled : D.IsPullback f safe H) (R : Divisor Y)
  (fixed : ∀ (s : D.divisorialSubmodule ⊤) (h : pullSec f cart pulled s ≠ 0),
    R ≤ H.zeroDivisor (pullSec f cart pulled s) h)

/-- Removing a fixed Weil part from all pulled sections preserves addition and
the underlying rational function. -/
def thresholdResidualMap : D.divisorialSubmodule ⊤ →+ (H - R).divisorialSubmodule ⊤ where
  toFun s := ⟨(pullSec f cart pulled s).1, by
    by_cases h : pullSec f cart pulled s = 0
    · rw [h]
      exact ((H - R).divisorialSubmodule ⊤).zero_mem
    · exact threshold_subtract_mem H R _ h (fixed s h)⟩
  map_zero' := Subtype.ext (congrArg (fun z : H.divisorialSubmodule ⊤ => z.val)
    (map_zero (pullSec f cart pulled)))
  map_add' s t := Subtype.ext (congrArg (fun z : H.divisorialSubmodule ⊤ => z.val)
    (map_add (pullSec f cart pulled) s t))

/-- The residual map commutes with scalars in the original field. -/
theorem thresholdResidualMap_field_smul {k : Type u} [Field k] (sX : X ⟶ Spec (.of k))
    (c : k) (s : D.divisorialSubmodule ⊤) :
    thresholdResidualMap f cart pulled R fixed (scalarsToGlobalSections k sX c • s) =
    scalarsToGlobalSections k (f ≫ sX) c • thresholdResidualMap f cart pulled R fixed s := by
  apply Subtype.ext
  have h : pullSec f cart pulled (scalarsToGlobalSections k sX c • s) =
      scalarsToGlobalSections k (f ≫ sX) c • pullSec f cart pulled s := by
    rw [pullSec_smul]
    congr 1
  exact congrArg (fun z : H.divisorialSubmodule ⊤ => z.val) h

/-- Dividing the same rational section by the fixed part subtracts its exact
Weil coefficients from the zero divisor, and commutes with actual pullback. -/
theorem thresholdResidualMap_zeroDivisor (s : D.divisorialSubmodule ⊤) (hs : s ≠ 0)
    (bs : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉
      (D.zeroDivisor s hs).supp) :
    ∃ h : thresholdResidualMap f cart pulled R fixed s ≠ 0,
      (D.zeroDivisor s hs).IsPullback f bs
        ((H - R).zeroDivisor (thresholdResidualMap f cart pulled R fixed s) h + R) := by
  obtain ⟨hp, pb⟩ := isPullback_zeroDivisor_pullSec f cart pulled s hs bs
  let r := thresholdResidualMap f cart pulled R fixed s
  have hr : r ≠ 0 := fun e => hp (Subtype.ext
    (congrArg (fun z : (H - R).divisorialSubmodule ⊤ => z.val) e))
  refine ⟨hr, ?_⟩
  have eqn : (H - R).zeroDivisor r hr + R = H.zeroDivisor (pullSec f cart pulled s) hp := by
    rw [Divisor.zeroDivisor_eq, Divisor.zeroDivisor_eq]
    have hφ : (Divisor.isUnit_sectionToRationalFunctions hr).unit =
        (Divisor.isUnit_sectionToRationalFunctions hp).unit := Units.ext rfl
    rw [hφ]
    abel
  exact eqn.symm ▸ pb

end FanoThreefolds.PanelE
