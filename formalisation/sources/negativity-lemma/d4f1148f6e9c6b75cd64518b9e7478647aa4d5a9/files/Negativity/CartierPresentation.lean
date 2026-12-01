import Negativity.CartierLocalModule

/-!
Cartier divisor charts with transition functions that are actual regular
units. Valuation equality alone is not used as a substitute for the unit
condition; proving the converse on a normal scheme is a separate Hartogs
type theorem. These charts are the gluing data for `O(D)`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A rational function is a regular unit near a given point. -/
def IsRegularUnitAt {Y : Scheme.{u}} [IsIntegral Y]
    (h : Y.functionField) (x : Y) : Prop :=
  ∃ U : Y.Opens, ∃ hx : x ∈ U,
    ∃ a : Γ(Y, U), IsUnit a ∧
      (letI : Nonempty U := ⟨⟨x, hx⟩⟩
       Y.germToFunctionField U a = h)

/-- A regular unit has no codimension-one zero or pole at the point.
At points of other codimension Mathlib's `ord` is zero by definition. -/
theorem IsRegularUnitAt.ord_eq_zero {Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {h : Y.functionField} {x : Y} (hh : IsRegularUnitAt h x) :
    Y.ord h x = 0 := by
  obtain ⟨U, hx, a, ha, heq⟩ := hh
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [← heq]
  exact Y.ord_of_isUnit ha hx

/-- An explicit Cartier presentation of a Weil divisor. On overlaps the
ratio of local equations is required to be a genuine regular unit. -/
structure CartierPresentation {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] (D : QWeilDivisor Y) where
  chart : Y → Y.Opens
  mem_chart : ∀ y : Y, y ∈ chart y
  equation : Y → Y.functionField
  equation_ne_zero : ∀ y, equation y ≠ 0
  order_eq : ∀ y z : Y, z ∈ chart y →
    (D : AlgebraicCycle Y ℚ) z = (Y.ord (equation y) z : ℚ)
  transition : ∀ y y' x : Y,
    x ∈ chart y → x ∈ chart y' →
      IsRegularUnitAt (equation y / equation y') x

/-- A rational Weil divisor is Q-Cartier when some positive integral multiple
has an actual Cartier presentation with regular-unit transition functions.
This is the standard Cartier-cocycle definition; it makes no additional
assumption on the final theorem. -/
def IsQCartier {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (D : QWeilDivisor Y) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Nonempty (CartierPresentation (n • D))

/-- A Cartier presentation supplies local rational equations for the
underlying Weil divisor. -/
theorem CartierPresentation.isCartier {Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) : IsCartier D := by
  intro y
  exact ⟨P.chart y, P.mem_chart y, P.equation y,
    P.equation_ne_zero y, P.order_eq y⟩

/-- An honest Cartier presentation yields Q-Cartierness with multiplier one. -/
theorem CartierPresentation.isQCartier {Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) : IsQCartier D := by
  refine ⟨1, by omega, ?_⟩
  simpa using (⟨P⟩ : Nonempty (CartierPresentation D))

/-- An honest Cartier presentation also satisfies the earlier diagnostic
codimension-one local-order criterion. -/
theorem CartierPresentation.isQCartierByOrders {Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    IsQCartierByOrders D := by
  refine ⟨1, by omega, ?_⟩
  intro y
  refine ⟨P.chart y, P.mem_chart y, P.equation y,
    P.equation_ne_zero y, ?_⟩
  intro z hz
  simpa using P.order_eq y z hz

/-- Two nonzero local equations with regular-unit ratio define identical
fractional ideals on a neighborhood of the point. -/
theorem localFractionalIdeal_eq_of_regularUnitRatio
    {Y : Scheme.{u}} [IsIntegral Y]
    {g h : Y.functionField} (hg : g ≠ 0) (_hh : h ≠ 0)
    {x : Y} (hr : IsRegularUnitAt (g / h) x) :
    ∃ U : Y.Opens, ∃ hx : x ∈ U,
      letI : Nonempty U := ⟨⟨x, hx⟩⟩
      localFractionalIdeal U g = localFractionalIdeal U h := by
  obtain ⟨U, hx, a, ha, heq⟩ := hr
  refine ⟨U, hx, ?_⟩
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  let v : Γ(Y, U)ˣ := ha.unit
  apply localFractionalIdeal_eq_of_unit U g h v
  change (algebraMap Γ(Y, U) Y.functionField) a = g / h at heq
  change (algebraMap Γ(Y, U) Y.functionField) (v : Γ(Y, U)) * g⁻¹ = h⁻¹
  rw [show (v : Γ(Y, U)) = a from ha.unit_spec, heq]
  rw [div_eq_mul_inv, mul_comm g h⁻¹, mul_assoc, mul_inv_cancel₀ hg, mul_one]

end Negativity
