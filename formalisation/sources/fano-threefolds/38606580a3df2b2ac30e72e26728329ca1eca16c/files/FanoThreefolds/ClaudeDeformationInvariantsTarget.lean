import FanoThreefolds.APIDeformationRelationTarget
open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

/-- The actual numerical Picard number of the given scheme over its field. -/
def HasPicardNumber {k : Type u} [Field k] (X : SchemeOverField k) (rho : ℕ∞) : Prop :=
  ∃ v : IsProjectiveVariety k X.map, letI := v
    MMP.Mori.picardNumber X.map = rho

/-- Divisibility of the actual intrinsic anticanonical class in integral Picard. -/
def AnticanonicalDivisible {k : Type u} [Field k]
    (X : SchemeOverField k) (n : ℤ) : Prop :=
  ∃ (v : IsProjectiveVariety k X.map) (sm : Smooth X.map)
    (dim : topologicalKrullDim X.obj = 3),
    letI := v
    letI := sm
    let A := sheafDual (canonicalBundle X.map)
    let inv := PanelG.threefoldAnticanonicalInvertible X.map dim
    let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    ∃ L : X.obj.picardGroup, X.obj.picardClass A h = n • L

/-- The greatest positive divisor of the actual anticanonical Picard class. -/
def HasExactIndex {k : Type u} [Field k] (X : SchemeOverField k) (r : ℤ) : Prop :=
  IsGreatest {n : ℤ | 0 < n ∧ AnticanonicalDivisible X n} r

/-- Actual cubic intersection of the intrinsic anticanonical invertible sheaf. -/
def HasAnticanonicalVolume {k : Type u} [Field k]
    (X : SchemeOverField k) (vol : ℤ) : Prop :=
  ∃ (v : IsProjectiveVariety k X.map) (sm : Smooth X.map)
    (dim : topologicalKrullDim X.obj = 3),
    letI := v
    letI := sm
    letI invA : Stacks.Ample.IsInvertibleModule X.obj
      (sheafDual (canonicalBundle X.map)) :=
        PanelG.threefoldAnticanonicalInvertible X.map dim
    selfIntersectionNumber k X.map (𝟙 X.obj) 3 dim.le
      (sheafDual (canonicalBundle X.map)) = vol

/-- Degree is recorded by (-K)^3=r^3*d; for r=1, d=2g-2.
This is not an abstract label supplied without geometric evidence. -/
def HasNumericalLabel {k : Type u} [Field k]
    (X : SchemeOverField k) (rho : ℕ∞) (r d : ℤ) : Prop :=
  HasPicardNumber X rho ∧ HasExactIndex X r ∧
    HasAnticanonicalVolume X (r^3*d)

def DeformationInvariantsStatement : Prop :=

  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X Z : SchemeOverField k), FanoMember X → DeformationEquivalent X Z →
    FanoMember Z ∧
    (∀ rho : ℕ∞, HasPicardNumber X rho ↔ HasPicardNumber Z rho) ∧
    (∀ n : ℤ, AnticanonicalDivisible X n ↔ AnticanonicalDivisible Z n) ∧
    (∀ r : ℤ, HasExactIndex X r ↔ HasExactIndex Z r) ∧
    (∀ vol : ℤ, HasAnticanonicalVolume X vol ↔ HasAnticanonicalVolume Z vol) ∧
    (∀ (rho : ℕ∞) (r d : ℤ), HasNumericalLabel X rho r d ↔ HasNumericalLabel Z rho r d)

def ExpandedDeformationInvariantsStatement : Prop :=

  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X Z : SchemeOverField k), FanoMember X → DeformationEquivalent X Z →
    FanoMember Z ∧
    (∀ rho : ℕ∞, HasPicardNumber X rho ↔ HasPicardNumber Z rho) ∧
    (∀ n : ℤ, AnticanonicalDivisible X n ↔ AnticanonicalDivisible Z n) ∧
    (∀ r : ℤ, HasExactIndex X r ↔ HasExactIndex Z r) ∧
    (∀ vol : ℤ, HasAnticanonicalVolume X vol ↔ HasAnticanonicalVolume Z vol) ∧
    (∀ (rho : ℕ∞) (r d : ℤ), HasNumericalLabel X rho r d ↔ HasNumericalLabel Z rho r d)

example : DeformationInvariantsStatement.{u} = ExpandedDeformationInvariantsStatement.{u} := rfl
end FanoThreefolds.PanelF.Claude20261208
