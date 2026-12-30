import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-! Version 13, coordinate-graph branch. For an actual basis of
differentials, prescribed lifts of the coordinates determine at most
one lift over a square-zero thickening. With formal smoothness such a
lift exists, by correcting an initial lift by a derivation. -/

open Module KaehlerDifferential
open scoped KaehlerDifferential
universe u v w
namespace RationalCurves.EtaleChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} (t : ι → A) (b : Basis ι A Ω[A⁄R])
  (hb : ∀ j, b j = D R A (t j)) {B : Type w} [CommRing B] [Algebra R B]

include hb

theorem unique_lift (I : Ideal B) (sq : I ^ 2 = ⊥) (f g : A →ₐ[R] B)
    (e : (Ideal.Quotient.mkₐ R I).comp f = (Ideal.Quotient.mkₐ R I).comp g)
    (h : ∀ j, f (t j) = g (t j)) : f = g := by
  letI := g.toRingHom.toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let d := derivationToSquareZeroOfLift I sq f e
  have hz : d.liftKaehlerDifferential = 0 := by
    apply b.ext
    intro j
    rw [hb, Derivation.liftKaehlerDifferential_comp_D]
    apply Subtype.ext
    change f (t j) - g (t j) = 0
    exact sub_eq_zero.mpr (h j)
  ext a
  have h₀ : d a = 0 := by rw [← Derivation.liftKaehlerDifferential_comp_D, hz]; rfl
  exact sub_eq_zero.mp (congrArg (fun v : I => (v : B)) h₀)

theorem prescribe (I : Ideal B) (sq : I ^ 2 = ⊥) (f : A →ₐ[R] B)
    (x : ι → B) (h : ∀ j, Ideal.Quotient.mk I (x j) = Ideal.Quotient.mk I (f (t j))) :
    ∃ g : A →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp g = (Ideal.Quotient.mkₐ R I).comp f ∧
      ∀ j, g (t j) = x j := by
  letI := f.toRingHom.toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let y (j : ι) : I := ⟨x j - f (t j), Ideal.Quotient.eq.mp (h j)⟩
  let d := (b.constr A y).compDer (D R A)
  refine ⟨liftOfDerivationToSquareZero I sq d, AlgHom.ext fun a =>
    liftOfDerivationToSquareZero_mk_apply I sq d a, fun j => ?_⟩
  have ht : d (t j) = y j := by
    change b.constr A y (D R A (t j)) = _
    rw [← hb, Basis.constr_basis]
  rw [liftOfDerivationToSquareZero_apply, ht]
  exact sub_add_cancel _ _

end
end RationalCurves.EtaleChart
