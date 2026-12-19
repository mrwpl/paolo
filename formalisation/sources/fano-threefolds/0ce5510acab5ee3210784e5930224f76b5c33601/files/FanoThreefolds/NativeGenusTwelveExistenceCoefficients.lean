import FanoThreefolds.NativeGenusTwelveExistenceModel
import FanoThreefolds.NativeGenusTwelveConstructionEquations
import FanoThreefolds.NativeGenusTwelveConstructionReferenceNet
import Mathlib.Data.Fintype.Prod

open AlgebraicGeometry MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelve.Existence
noncomputable section

theorem card_index : Fintype.card Index = 63 := by
  change Fintype.card (Fin 3 × {p : Fin 7 × Fin 7 // p.1 < p.2}) = 63
  rw [Fintype.card_prod,Fintype.card_subtype,Fintype.card_product_filter_lt,
    Fintype.card_fin,Fintype.card_fin]
  decide

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

theorem diagonal_zero (a : Index → R) (r : Fin 3) (i : Fin 7) : netOf a r i i = 0 := by
  simp [netOf]

theorem skew (a : Index → R) (r : Fin 3) (i j : Fin 7) :
    netOf a r i j = -netOf a r j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [netOf,h,not_lt.mpr h.le]
  · subst j
    simp [diagonal_zero]
  · simp [netOf,h,not_lt.mpr h.le]

theorem map_netOf (φ : R →+* S) (a : Index → R) :
    mapNet φ (netOf a) = netOf (fun i => φ (a i)) := by
  funext r
  ext i j
  simp only [mapNet,Matrix.map_apply,netOf,Matrix.of_apply]
  split_ifs <;> simp

private def alternating (D : Form R) : Prop :=
  (∀ i, D i i = 0) ∧ ∀ i j, D i j = -D j i

private theorem elementary_alt (i j : Fin 7) : alternating (Reference.elementary R i j) := by
  constructor
  · intro a
    simp [Reference.elementary,Prod.mk.injEq,and_comm]
  · intro a b
    simp [Reference.elementary,Prod.mk.injEq,and_comm,neg_sub]

private theorem add_alt {A B : Form R} (hA : alternating A) (hB : alternating B) :
    alternating (A + B) := by
  constructor
  · intro i
    simp [hA.1,hB.1]
  · intro i j
    rw [Matrix.add_apply,Matrix.add_apply,hA.2 i j,hB.2 i j,neg_add]

private theorem reference_alt (r : Fin 3) : alternating (Reference.net R r) := by
  fin_cases r
  · exact add_alt (add_alt (elementary_alt 0 5) (elementary_alt 1 4)) (elementary_alt 2 3)
  · exact add_alt (add_alt (elementary_alt 0 6) (elementary_alt 1 5))
      (add_alt (elementary_alt 2 4) (elementary_alt 2 4))
  · exact add_alt (add_alt (elementary_alt 1 6) (elementary_alt 2 5)) (elementary_alt 3 4)

variable (R)

/-- The upper entries of the same ordered net used for the construction. -/
def referenceTuple : Index → R := fun z => Reference.net R z.1 z.2.val.1 z.2.val.2

theorem netOf_referenceTuple : netOf (referenceTuple R) = Reference.net R := by
  funext r
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [netOf,referenceTuple,h]
  · subst j
    rw [diagonal_zero,(reference_alt (R := R) r).1]
  · simp only [netOf,Matrix.of_apply,dite_eq_right (not_lt.mpr h.le),dite_eq_left h,referenceTuple]
    exact ((reference_alt (R := R) r).2 i j).symm

abbrev universal : Net (MvPolynomial Index R) := netOf X

theorem specialize (φ : R →+* S) (a : Index → S) :
    mapNet (eval₂Hom φ a) (universal R) = netOf a := by
  rw [universal,map_netOf]
  simp only [eval₂Hom_X']

end
end FanoThreefolds.PanelE.GenusTwelve.Existence
