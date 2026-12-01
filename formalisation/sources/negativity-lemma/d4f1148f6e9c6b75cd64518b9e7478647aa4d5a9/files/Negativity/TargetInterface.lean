import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
Expression probe for the locked Negativity Lemma target. This file contains only
definitions whose geometric meanings can be given directly from pinned Mathlib APIs.
It contains no theorem proof and is not the final target statement.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A normal variety over `k`: integral, separated, finite type, with integrally
closed local rings. The field is not assumed algebraically closed or of
characteristic zero. -/
class IsNormalVariety {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) : Prop
    extends IsIntegral X, IsLocallyNoetherian X, IsSeparated sX,
      LocallyOfFiniteType sX, QuasiCompact sX where
  integrallyClosed_stalk : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- The *given* morphism restricts to an isomorphism between dense opens. -/
def IsBirationalMorphism {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∃ e : Y.PartialIso X, e.iso.hom ≫ e.target.ι = e.source.ι ≫ f

/-- Rational Weil divisors, as codimension-one algebraic cycles. -/
abbrev QWeilDivisor (X : Scheme.{u}) : Type _ :=
  AlgebraicCycle.weilDivisors X ℚ

/-- A divisor is effective when every prime-divisor coefficient is nonnegative. -/
def Effective {X : Scheme.{u}} (D : QWeilDivisor X) : Prop :=
  ∀ x : X, 0 ≤ (D : AlgebraicCycle X ℚ) x

/-- Coefficientwise effectivity for an arbitrary rational cycle. -/
def EffectiveCycle {X : Scheme.{u}} (D : AlgebraicCycle X ℚ) : Prop :=
  ∀ x : X, 0 ≤ D x

/-- Proper pushforward's underlying cycle, using codimension as weight.
For a birational morphism this is the ordinary pushforward of Weil divisors:
prime divisors with codimension-one image retain their generic degree and
exceptional ones contribute zero. -/
noncomputable def pushforwardCycle {Y X : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] (D : QWeilDivisor Y) : AlgebraicCycle X ℚ := by
  classical
  exact AlgebraicCycle.map f (fun y => Order.coheight y)
    (fun x => Order.coheight x) D

/-- Diagnostic local-order criterion for Q-Cartier divisors on a normal
variety. Its converse to an honest Cartier presentation needs the normal
domain height-one intersection theorem. The target uses `IsQCartier`, defined
after `CartierPresentation` with actual regular-unit transitions. -/
def IsQCartierByOrders {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (D : QWeilDivisor X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ g : X.functionField, g ≠ 0 ∧
      ∀ z : X, z ∈ U → (n : ℚ) * (D : AlgebraicCycle X ℚ) z = (X.ord g z : ℚ)

end Negativity
