import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- Plane degree and the three coefficients of the exceptional primes, in the
convention (dL-aE_0-bE_1-cE_2). -/
structure PlaneClass where
  degree : ℤ
  m₀ : ℤ
  m₁ : ℤ
  m₂ : ℤ
  deriving DecidableEq

def pairing (x y : PlaneClass) : ℤ :=
  x.degree*y.degree - x.m₀*y.m₀ - x.m₁*y.m₁ - x.m₂*y.m₂

def anti : PlaneClass := ⟨3,1,1,1⟩

def exceptional : Fin 6 → PlaneClass :=
  ![⟨0,-1,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,-1⟩,
    ⟨1,1,1,0⟩, ⟨1,1,0,1⟩, ⟨1,0,1,1⟩]

theorem classification (x : PlaneClass) :
    pairing x x = -1 ∧ pairing anti x = 1 ↔ ∃ i, x = exceptional i := by
  constructor
  · obtain ⟨d,a,b,c⟩ := x
    intro h
    rcases h with ⟨sq,deg⟩
    change d*d-a*a-b*b-c*c = -1 at sq
    change 3*d-1*a-1*b-1*c = 1 at deg
    have cauchy : (a+b+c)^2 ≤ 3*(a*a+b*b+c*c) := by
      nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]
    have sum : a+b+c = 3*d-1 := by omega
    rw [sum] at cauchy
    have dlo' : -2 ≤ 6*d := by nlinarith [sq_nonneg d]
    have dhi' : 6*d ≤ 8 := by nlinarith [sq_nonneg (d-1)]
    have dlo : 0 ≤ d := by omega
    have dhi : d ≤ 1 := by omega
    have coord (z : ℤ) (hz : z*z ≤ 2) : -1 ≤ z ∧ z ≤ 1 := by
      constructor
      · by_contra! q
        have bound : z ≤ -2 := by omega
        nlinarith [sq_nonneg (z+2)]
      · by_contra! q
        have bound : 2 ≤ z := by omega
        nlinarith [sq_nonneg (z-2)]
    have small : d*d ≤ 1 := by interval_cases d <;> decide
    obtain ⟨alo,ahi⟩ := coord a (by nlinarith [sq_nonneg b,sq_nonneg c])
    obtain ⟨blo,bhi⟩ := coord b (by nlinarith [sq_nonneg a,sq_nonneg c])
    obtain ⟨clo,chi⟩ := coord c (by nlinarith [sq_nonneg a,sq_nonneg b])
    interval_cases d <;> interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | decide | (exfalso; revert sq; decide) | (exfalso; revert deg; decide)
  · rintro ⟨i,rfl⟩
    fin_cases i <;> decide

/-- The opposite is characterized intrinsically by the intersection graph. The
intersection numbers and this uniqueness are preserved by every field action. -/
def IsOpposite (i j : Fin 6) : Prop :=
  i ≠ j ∧ pairing (exceptional i) (exceptional j) = 0 ∧
    ∀ v : Fin 6, pairing (exceptional i) (exceptional v) = 1 →
      pairing (exceptional j) (exceptional v) ≠ 1

instance (i j : Fin 6) : Decidable (IsOpposite i j) := by unfold IsOpposite; infer_instance

theorem unique_opposite : ∀ i : Fin 6, ∃! j : Fin 6, IsOpposite i j := by
  unfold ExistsUnique
  decide

theorem distinct_classes : Function.Injective exceptional := by decide

theorem numerical_data : ∀ i : Fin 6, pairing (exceptional i) (exceptional i) = -1 ∧
      pairing anti (exceptional i) = 1 := by decide

/-- Removing the last centre and the classes which need it leaves the three
curves on a degree-seven surface. Exactly one meets the other two. -/
def degreeSeven : Fin 3 → Fin 6 := ![0,1,3]

def IsCentral (i : Fin 3) : Prop := ∀ j : Fin 3, i ≠ j →
  pairing (exceptional (degreeSeven i)) (exceptional (degreeSeven j)) = 1

instance (i : Fin 3) : Decidable (IsCentral i) := by unfold IsCentral; infer_instance

theorem degreeSeven_classes : ∀ i, (exceptional i).m₂ = 0 ↔ ∃ j, i = degreeSeven j := by decide
theorem degreeSeven_unique_central : ∃! i : Fin 3, IsCentral i := by
  unfold ExistsUnique
  decide
theorem degreeEight_unique : ∃! i, (exceptional i).m₁ = 0 ∧ (exceptional i).m₂ = 0 := by
  unfold ExistsUnique
  decide

end FanoThreefolds.PanelB.DegreeBound.HighDegree
