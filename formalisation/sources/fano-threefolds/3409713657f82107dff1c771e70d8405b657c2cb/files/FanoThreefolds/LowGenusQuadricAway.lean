import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

open Polynomial

namespace FanoThreefolds.PanelE.QuadricFactorial

variable {R : Type*} [CommRing R]

noncomputable def linearRelation (a b : R) : R[X] := C a * X + C b

/-- After inverting `a`, adjoining a solution of `a*v+b=0` leaves exactly the
localization of the original coefficient ring. -/
noncomputable def linearRelationAwayEquiv (a b : R) :
    Localization.Away (AdjoinRoot.of (linearRelation a b) a) ≃+* Localization.Away a := by
  let F := linearRelation a b
  let B := AdjoinRoot F
  let p : R →+* B := AdjoinRoot.of F
  let S := Localization.Away a
  let T := Localization.Away (p a)
  let i : R →+* S := algebraMap R S
  let j : B →+* T := algebraMap B T
  let α : S := -i b * IsLocalization.Away.invSelf (S := S) a
  have scalar : i a * α = -i b := by
    calc
      _ = -i b * (i a * IsLocalization.Away.invSelf (S := S) a) := by dsimp [α]; ring
      _ = _ := by rw [show i a * IsLocalization.Away.invSelf (S := S) a = 1 from
        IsLocalization.Away.mul_invSelf a, mul_one]
  have relation : F.eval₂ i α = 0 := by
    simpa only [F, linearRelation, eval₂_add, eval₂_mul, eval₂_C, eval₂_X] using
      eq_neg_iff_add_eq_zero.mp scalar
  let e : B →+* S := AdjoinRoot.lift i α relation
  have coeff (r : R) : e (p r) = i r := AdjoinRoot.lift_of relation
  let v : B := AdjoinRoot.root F
  have root : e v = α := AdjoinRoot.lift_root relation
  have product : p a * v = -p b := by
    apply eq_neg_iff_add_eq_zero.mpr
    have eq : AdjoinRoot.mk F (C a * X + C b) = 0 := AdjoinRoot.mk_self
    simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using eq
  have unitS : IsUnit (e (p a)) := (coeff a).symm ▸
    (IsLocalization.Away.algebraMap_isUnit (S := S) a)
  have unitT : IsUnit (j (p a)) := IsLocalization.Away.algebraMap_isUnit (S := T) (p a)
  let forward : T →+* S := IsLocalization.Away.lift (p a) (S := T) (g := e) unitS
  let backward : S →+* T := IsLocalization.Away.lift a (S := S) (g := j.comp p) unitT
  have forward_mk (x : B) : forward (j x) = e x := IsLocalization.Away.lift_eq _ _ _
  have backward_mk (r : R) : backward (i r) = j (p r) := IsLocalization.Away.lift_eq _ _ _
  have root_inverse : backward (e v) = j v := by
    apply unitT.mul_left_cancel
    calc
      j (p a) * backward (e v) = backward (i a * α) := by rw [map_mul, backward_mk, root]
      _ = -j (p b) := by rw [scalar, map_neg, backward_mk]
      _ = j (p a) * j v := by rw [← j.map_mul, product, map_neg]
  refine RingEquiv.ofRingHom forward backward ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro r
    change forward (backward (i r)) = i r
    rw [backward_mk, forward_mk, coeff]
  · apply IsLocalization.ringHom_ext (Submonoid.powers (p a))
    apply AdjoinRoot.ringHom_ext (p := F)
    · apply RingHom.ext
      intro r
      change backward (forward (j (p r))) = j (p r)
      rw [forward_mk, coeff, backward_mk]
    · change backward (forward (j v)) = j v
      rw [forward_mk, root_inverse]

end FanoThreefolds.PanelE.QuadricFactorial
