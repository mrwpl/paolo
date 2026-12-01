import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Algebraic heart of the normalization lift: an algebra map on ambient
fields sends the integral closure of a base ring into the integral closure
of any larger coefficient ring, provided the two actions commute. -/

noncomputable section

namespace Negativity

universe u v w z

def integralClosureMapTowerTop
    (A : Type u) (B : Type v) (L : Type w) (K : Type z)
    [CommRing A] [CommRing B] [CommRing L] [CommRing K]
    [Algebra A B] [Algebra A L] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K]
    (g : L →ₐ[A] K) :
    integralClosure A L →ₐ[A] integralClosure B K := by
  refine {
    toFun x := ⟨g (x : L), (x.2.map g).tower_top⟩
    map_one' := by ext; exact map_one g
    map_mul' := by intro x y; ext; exact map_mul g (x : L) (y : L)
    map_zero' := by ext; exact map_zero g
    map_add' := by intro x y; ext; exact map_add g (x : L) (y : L)
    commutes' := ?_ }
  intro a
  apply Subtype.ext
  simp only [Subalgebra.coe_algebraMap, AlgHom.commutes]

@[simp]
theorem integralClosureMapTowerTop_coe
    (A : Type u) (B : Type v) (L : Type w) (K : Type z)
    [CommRing A] [CommRing B] [CommRing L] [CommRing K]
    [Algebra A B] [Algebra A L] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K]
    (g : L →ₐ[A] K) (x : integralClosure A L) :
    ((integralClosureMapTowerTop A B L K g x : integralClosure B K) : K) =
      g (x : L) := rfl

end Negativity
