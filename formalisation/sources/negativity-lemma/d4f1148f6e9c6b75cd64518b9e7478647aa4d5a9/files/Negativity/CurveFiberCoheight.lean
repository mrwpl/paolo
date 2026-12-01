import Negativity.ProjectiveFiberResidueDegree

/-! Fiber points of a dominant map from an integral curve have
codimension one when their target is nongeneric. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

/-- Every nongeneric point of a one-dimensional integral scheme has
coheight one. -/
theorem coheight_eq_one_of_ne_genericPoint
    (C : Scheme.{u}) [IsIntegral C]
    (hC : Order.krullDim C = 1) (x : C)
    (hx : x ≠ genericPoint C) : coheight x = 1 := by
  have hle : coheight x ≤ 1 := by
    have h := coheight_le_krullDim x
    rw [hC] at h
    exact (WithBot.coe_le_coe.mp h)
  have hpos : 0 < coheight x := by
    rw [coheight_pos]
    intro hmax
    have hg : x = genericPoint C := by
      have htop : x ≤ genericPoint C := le_top
      have hback : genericPoint C ≤ x := hmax htop
      apply Inseparable.eq
      apply inseparable_iff_specializes_and.mpr
      constructor
      · exact hback
      · exact htop
    exact hx hg
  have hone : (1 : ℕ∞) ≤ coheight x := by
    have := (ENat.add_one_le_iff (by simp : (0 : ℕ∞) ≠ ⊤)).mpr hpos
    simpa using this
  exact le_antisymm hle hone

/-- If a map sends the generic point to the generic point, a point over
a nongeneric target point is codimension one on a curve. -/
theorem coheight_eq_one_of_fiber_nongeneric
    {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y]
    (hC : Order.krullDim C = 1) (f : C ⟶ Y)
    (hgeneric : f (genericPoint C) = genericPoint Y)
    (x : C) (hx : f x ≠ genericPoint Y) :
    coheight x = 1 := by
  apply coheight_eq_one_of_ne_genericPoint C hC x
  intro h
  exact hx (h ▸ hgeneric)

/-- A point of an affine open whose corresponding prime is nonzero
cannot be the generic point of an integral scheme. -/
theorem affinePoint_ne_genericPoint_of_prime_ne_bot
    (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) (hU : IsAffineOpen U) (x : U)
    (hprime : (hU.primeIdealOf x).asIdeal ≠ ⊥) :
    (x : X) ≠ genericPoint X := by
  intro hx
  haveI : Nonempty U := ⟨x⟩
  have hgeneric := hU.primeIdealOf_genericPoint
  have hsame : x = ⟨genericPoint X,
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
        (by simpa using (show (U : Set X).Nonempty from ⟨x, x.2⟩))⟩ :=
    Subtype.ext hx
  rw [hsame] at hprime
  rw [hgeneric, genericPoint_eq_bot_of_affine] at hprime
  exact hprime rfl

/-- A point over a nonzero prime under an injective affine-chart ring
map has coheight one on an integral curve. This is the precise
codimension input for the zero/infinity fiber length-order theorem. -/
theorem affineFiberPoint_coheight_one
    (C : Scheme.{u}) [IsIntegral C]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) (x : U)
    {R : Type u} [CommRing R]
    (F : R →+* Γ(C, U)) (hF : Function.Injective F)
    (p : Ideal R) (hp : p ≠ ⊥)
    (hOver : p = (hU.primeIdealOf x).asIdeal.comap F) :
    coheight (x : C) = 1 := by
  let q := (hU.primeIdealOf x).asIdeal
  have hq : q ≠ ⊥ := by
    intro hbot
    apply hp
    change (hU.primeIdealOf x).asIdeal = ⊥ at hbot
    rw [hOver, hbot]
    exact (RingHom.injective_iff_ker_eq_bot F).mp hF
  exact coheight_eq_one_of_ne_genericPoint C hC x
    (affinePoint_ne_genericPoint_of_prime_ne_bot C U hU x hq)

/-- Every prime in the affine fiber over a nonzero target prime gives a
codimension-one geometric point on an integral curve. -/
theorem affineFiberPrime_coheight_one
    {C Y : Scheme.{u}} [IsIntegral C]
    (hC : Order.krullDim C = 1) (f : C ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (V : C.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (y : U)
    (hF : Function.Injective (f.appLE U V hVU).hom)
    (hp : (hU.primeIdealOf y).asIdeal ≠ ⊥)
    (q : (letI : Algebra Γ(Y, U) Γ(C, V) :=
      (f.appLE U V hVU).hom.toAlgebra
      (hU.primeIdealOf y).asIdeal.primesOver Γ(C, V))) :
    coheight ((affineChart_primesOverEquivFiber f U hU V hV hVU y q).1 : C) = 1 := by
  letI : Algebra Γ(Y, U) Γ(C, V) := (f.appLE U V hVU).hom.toAlgebra
  let E := affineChart_primesOverEquivFiber f U hU V hV hVU y
  let x := (E q).1
  have hq : (hV.primeIdealOf x).asIdeal = q.1 :=
    affineChart_primesOverEquivFiber_primeIdeal f U hU V hV hVU y q
  apply affineFiberPoint_coheight_one C hC V hV x
    (f.appLE U V hVU).hom hF (hU.primeIdealOf y).asIdeal hp
  rw [hq]
  change (hU.primeIdealOf y).asIdeal = q.1.under Γ(Y, U)
  exact q.2.2.over

end Negativity
