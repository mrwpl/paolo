import Negativity.NegativityReductionOrderAtCenter
import Negativity.ExceptionalCycleRatio

/-! The actual order function of a nonzero rational function regular on an
open set is nonnegative there.  If its base-stalk representative is a
nonunit at every negative component, the finite-ratio boundary lemma applies
to this genuine principal order function. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem schemeOrd_nonneg_on_open_of_stalkRegular
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (h : Y.functionField) (hh : h ≠ 0)
    (V : Y.Opens)
    (hregular : ∀ z : Y, z ∈ V → h ∈ stalkRegularSubring Y z) :
    ∀ z : Y, z ∈ V → 0 ≤ (Y.ord h z : ℚ) := by
  intro z hz
  by_cases hcodim : coheight z = 1
  · exact_mod_cast ord_nonneg_of_mem_stalkRegularSubring
      Y h hh z hcodim (hregular z hz)
  · rw [Y.ord_eq_zero_of_coheight_neq_one hcodim h]
    exact le_refl _

/-- An actual nonzero rational function obtained from base-stalk nonunits
selects a rational boundary coefficient.  The hypotheses isolate precisely
the remaining task of constructing one such function on the chosen affine
neighborhood; no function is invented by this theorem. -/
theorem exists_principal_order_ratio_boundary
    {Y X : Scheme.{u}} [CompactSpace Y]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) (D : QWeilDivisor Y)
    (h : Y.functionField) (hh : h ≠ 0)
    (V : Y.Opens)
    (hregular : ∀ z : Y, z ∈ V → h ∈ stalkRegularSubring Y z)
    (hvanishes : ∀ z : Y, z ∈ V →
      ((D : AlgebraicCycle Y ℚ) z) < 0 →
        ∃ a : X.presheaf.stalk (f.base z),
          ¬ IsUnit a ∧
          h = algebraMap (Y.presheaf.stalk z) Y.functionField
            (f.stalkMap z a))
    (hneg : ∃ z : Y, z ∈ V ∧
      ((D : AlgebraicCycle Y ℚ) z) < 0) :
    ∃ y : Y, y ∈ V ∧ ((D : AlgebraicCycle Y ℚ) y) < 0 ∧
      0 < (-((D : AlgebraicCycle Y ℚ) y)) / (Y.ord h y : ℚ) ∧
      ((D : AlgebraicCycle Y ℚ) y) +
        ((-((D : AlgebraicCycle Y ℚ) y)) / (Y.ord h y : ℚ)) *
          (Y.ord h y : ℚ) = 0 ∧
      ∀ z : Y, z ∈ V →
        0 ≤ ((D : AlgebraicCycle Y ℚ) z) +
          ((-((D : AlgebraicCycle Y ℚ) y)) / (Y.ord h y : ℚ)) *
            (Y.ord h z : ℚ) := by
  apply exists_principal_ratio_boundary D V (fun z => (Y.ord h z : ℚ))
    (schemeOrd_nonneg_on_open_of_stalkRegular Y h hh V hregular)
  · intro z hz hzneg
    obtain ⟨a, ha, heq⟩ := hvanishes z hz hzneg
    have hco : coheight z = 1 :=
      negative_coefficient_coheight_one D z hzneg
    exact_mod_cast normalScheme_ord_pos_of_pulled_base_nonunit
      hnormalY f z hco a ha h hh heq
  · exact hneg

end Negativity
