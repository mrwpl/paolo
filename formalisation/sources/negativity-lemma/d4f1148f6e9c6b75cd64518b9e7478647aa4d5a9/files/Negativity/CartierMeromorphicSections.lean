import Negativity.CechPullback
import Negativity.MeromorphicSheaf

/-!
Pointwise local regularity for meromorphic sections of a Cartier divisor.
This is the additive part of the fractional-ideal sheaf `O(D)`. It is not yet
asserted to be a sheaf of modules: scalar and restriction compatibility and
local triviality must be proved separately.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Rational functions regular at a point form the image of the stalk in
the function field. -/
def stalkRegularSubring (Y : Scheme.{u}) [IsIntegral Y] (x : Y) :
    Subring Y.functionField :=
  (algebraMap (Y.presheaf.stalk x) Y.functionField).range

/-- A rational function regular in the local ring at `x` is represented by
a genuine regular section on some smaller neighborhood of `x`. -/
theorem exists_local_regular_representative
    (Y : Scheme.{u}) [IsIntegral Y]
    {h : Y.functionField} {x : Y} (hh : h ∈ stalkRegularSubring Y x)
    (U : Y.Opens) (hx : x ∈ U) :
    ∃ V : Y.Opens, ∃ hVU : V ≤ U, ∃ hxV : x ∈ V,
      ∃ a : Γ(Y, V),
        (letI : Nonempty V := ⟨⟨x, hxV⟩⟩
         Y.germToFunctionField V a = h) := by
  obtain ⟨t, ht⟩ := hh
  obtain ⟨V, hVU, hxV, a, ha⟩ :=
    Y.presheaf.exists_le_germ_eq t hx
  refine ⟨V, hVU, hxV, a, ?_⟩
  letI : Nonempty V := ⟨⟨x, hxV⟩⟩
  rw [← Y.algebraMap_germ_eq_germToFunctionField hxV a, ha]
  exact ht

/-- A rational function represented by a regular unit near `x` lies in the
image of the local ring at `x`. -/
theorem IsRegularUnitAt.mem_stalkRegularSubring
    {Y : Scheme.{u}} [IsIntegral Y]
    {h : Y.functionField} {x : Y} (hh : IsRegularUnitAt h x) :
    h ∈ stalkRegularSubring Y x := by
  obtain ⟨U, hx, a, _, heq⟩ := hh
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  refine ⟨Y.presheaf.germ U x hx a, ?_⟩
  exact (Y.algebraMap_germ_eq_germToFunctionField hx a).trans heq

/-- The inverse of a regular unit is also regular at the same point. -/
theorem IsRegularUnitAt.inv_mem_stalkRegularSubring
    {Y : Scheme.{u}} [IsIntegral Y]
    {h : Y.functionField} {x : Y} (hh : IsRegularUnitAt h x) :
    h⁻¹ ∈ stalkRegularSubring Y x := by
  obtain ⟨U, hx, a, ha, heq⟩ := hh
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  let v : Γ(Y, U)ˣ := ha.unit
  let w : (Y.presheaf.stalk x)ˣ :=
    Units.map (Y.presheaf.germ U x hx).hom v
  have hw : algebraMap (Y.presheaf.stalk x) Y.functionField (w : Y.presheaf.stalk x) = h := by
    change algebraMap (Y.presheaf.stalk x) Y.functionField
      (Y.presheaf.germ U x hx (v : Γ(Y, U))) = h
    rw [show (v : Γ(Y, U)) = a from ha.unit_spec,
      Y.algebraMap_germ_eq_germToFunctionField]
    exact heq
  refine ⟨(w⁻¹ : (Y.presheaf.stalk x)ˣ), ?_⟩
  simpa [hw] using congrArg Inv.inv hw

/-- The fractional-ideal condition at a point does not depend on which
Cartier chart containing that point supplies the local equation. -/
theorem CartierPresentation.regular_mul_equation_iff
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (x y : Y) (hxy : x ∈ P.chart y) (v : Y.functionField) :
    v * P.equation x ∈ stalkRegularSubring Y x ↔
      v * P.equation y ∈ stalkRegularSubring Y x := by
  constructor
  · intro hv
    have hr : P.equation y =
        P.equation x * (P.equation y / P.equation x) := by
      field_simp [P.equation_ne_zero x]
    rw [hr, ← mul_assoc]
    exact (stalkRegularSubring Y x).mul_mem hv
      (P.transition y x x hxy (P.mem_chart x)).mem_stalkRegularSubring
  · intro hv
    have hr : P.equation x =
        P.equation y * (P.equation x / P.equation y) := by
      field_simp [P.equation_ne_zero y]
    rw [hr, ← mul_assoc]
    exact (stalkRegularSubring Y x).mul_mem hv
      (P.transition x y x (P.mem_chart x) hxy).mem_stalkRegularSubring

/-- The pointwise fractional-ideal condition for a meromorphic section.
The local equation is multiplied *after* the meromorphic value is taken;
it is never restricted to a curve inside the divisor's support. -/
def CartierPresentation.IsMeromorphicSection
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : Y.Opens) [Nonempty U]
    (s : Γ(meromorphicSheaf Y, U)) : Prop :=
  ∀ x : Y, x ∈ U →
    meromorphicSectionValue Y U s * P.equation x ∈ stalkRegularSubring Y x

/-- The pointwise Cartier fractional-ideal condition is an additive
subgroup of meromorphic sections on each nonempty open. -/
def CartierPresentation.meromorphicSectionsAddSubgroup
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : Y.Opens) [Nonempty U] :
    AddSubgroup Γ(meromorphicSheaf Y, U) where
  carrier := {s | P.IsMeromorphicSection U s}
  zero_mem' := by
    intro x hx
    simp only [meromorphicSectionValue_zero, zero_mul]
    exact (stalkRegularSubring Y x).zero_mem
  add_mem' := by
    intro s t hs ht x hx
    change meromorphicSectionValue Y U (s + t) * P.equation x ∈
      stalkRegularSubring Y x
    rw [meromorphicSectionValue_add, add_mul]
    exact (stalkRegularSubring Y x).add_mem (hs x hx) (ht x hx)
  neg_mem' := by
    intro s hs x hx
    change meromorphicSectionValue Y U (-s) * P.equation x ∈
      stalkRegularSubring Y x
    have hneg : meromorphicSectionValue Y U (-s) =
        - meromorphicSectionValue Y U s := by
      exact (meromorphicSectionsAddEquiv Y U).map_neg s
    rw [hneg, neg_mul]
    exact (stalkRegularSubring Y x).neg_mem (hs x hx)

/-- The genuine local fractional-ideal module on a nonempty open, before
proving restriction compatibility and the sheaf condition. -/
def CartierPresentation.meromorphicSectionsSubmodule
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : Y.Opens) [Nonempty U] :
    Submodule Γ(Y, U) Γ(meromorphicSheaf Y, U) where
  carrier := {s | P.IsMeromorphicSection U s}
  zero_mem' := by
    intro x hx
    simp only [meromorphicSectionValue_zero, zero_mul]
    exact (stalkRegularSubring Y x).zero_mem
  add_mem' := by
    intro s t hs ht x hx
    change meromorphicSectionValue Y U (s + t) * P.equation x ∈
      stalkRegularSubring Y x
    rw [meromorphicSectionValue_add, add_mul]
    exact (stalkRegularSubring Y x).add_mem (hs x hx) (ht x hx)
  smul_mem' := by
    intro a s hs x hx
    change meromorphicSectionValue Y U (a • s) * P.equation x ∈
      stalkRegularSubring Y x
    rw [meromorphicSectionValue_smul, mul_assoc]
    have ha : Y.germToFunctionField U a ∈ stalkRegularSubring Y x := by
      refine ⟨Y.presheaf.germ U x hx a, ?_⟩
      exact Y.algebraMap_germ_eq_germToFunctionField hx a
    exact (stalkRegularSubring Y x).mul_mem ha (hs x hx)

/-- The pointwise Cartier fractional-ideal condition survives restriction
between nonempty opens. -/
theorem CartierPresentation.meromorphicSectionsSubmodule_map
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    {U V : Y.Opens} (i : U ⟶ V) [Nonempty U] [Nonempty V]
    {s : Γ(meromorphicSheaf Y, V)}
    (hs : s ∈ P.meromorphicSectionsSubmodule V) :
    (meromorphicSheaf Y).presheaf.map i.op s ∈
      P.meromorphicSectionsSubmodule U := by
  intro x hx
  change meromorphicSectionValue Y U
      ((meromorphicSheaf Y).presheaf.map i.op s) * P.equation x ∈
        stalkRegularSubring Y x
  rw [meromorphicSectionValue_restrict Y i s]
  exact hs x (i.le hx)

end Negativity
