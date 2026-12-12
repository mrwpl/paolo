import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial
namespace FanoThreefolds.PanelE.GenusSeven.Pentagon
noncomputable section

def equation (k : Type*) [CommRing k] : k[X] := X ^ 12 - X
abbrev RootAlgebra (k : Type*) [CommRing k] := AdjoinRoot (equation k)

theorem equation_monic (k : Type*) [Field k] : (equation k).Monic := by
  apply monic_X_pow_sub
  rw [degree_X]
  decide

theorem equation_degree (k : Type*) [Field k] : (equation k).degree = 12 := by
  unfold equation
  calc
    _ = (X ^ 12 : k[X]).degree := degree_sub_eq_left_of_degree_lt (by
      rw [degree_X, degree_X_pow]
      decide)
    _ = 12 := (degree_X_pow 12).trans (by decide : ((12 : ℕ) : WithBot ℕ) = 12)

theorem root_equation (k : Type*) [CommRing k] :
    AdjoinRoot.root (equation k) ^ 12 = AdjoinRoot.root (equation k) := by
  apply sub_eq_zero.mp
  have h := AdjoinRoot.mk_self (f := equation k)
  change AdjoinRoot.mk (equation k) (X ^ 12 - X) = 0 at h
  simpa only [map_sub, map_pow, AdjoinRoot.root] using h

theorem root_rank (k : Type*) [Field k] : Module.finrank k (RootAlgebra k) = 12 := by
  calc
    _ = Fintype.card (Fin (equation k).natDegree) :=
      Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' (equation_monic k)).basis
    _ = 12 := by rw [Fintype.card_fin, natDegree_eq_of_degree_eq_some (equation_degree k)]

/-- The derivative is a unit in the quotient, including at the zero root. -/
theorem root_etale (k : Type*) [Field k] [CharZero k] : Algebra.Etale k (RootAlgebra k) := by
  let t : k[X] := X
  let c : k[X] := C (11 : k)⁻¹
  have eleven : c * 11 = 1 := by
    change C (11 : k)⁻¹ * 11 = 1
    rw [← C_ofNat, ← map_mul, inv_mul_cancel₀ (by norm_num : (11 : k) ≠ 0), map_one]
  have deriv : (equation k).derivative = 12 * t ^ 11 - 1 := by
    norm_num [equation, t, derivative_pow, C_ofNat]
  let v := 12 * c * t ^ 11 - 1
  let w := -(144 * c * t ^ 10)
  have bezout : (equation k).derivative * v + equation k * w = 1 := by
    rw [deriv]
    change (12*t^11-1)*(12*c*t^11-1) + (t^12-t)*(-(144*c*t^10)) = 1
    linear_combination 12*t^11*eleven
  let Q : StandardEtalePair k := ⟨equation k, equation_monic k, 1, ⟨v, w, 0, by simpa using bezout⟩⟩
  have hu : IsUnit (AdjoinRoot.mk Q.f Q.g) := by
    change IsUnit (AdjoinRoot.mk (equation k) 1)
    simp
  letI : IsLocalization.Away (AdjoinRoot.mk Q.f Q.g) (AdjoinRoot Q.f) :=
    IsLocalization.away_of_isUnit_of_bijective _ hu Function.bijective_id
  exact Algebra.Etale.of_equiv (Q.equivAwayAdjoinRoot.trans
    ((IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk Q.f Q.g))
      (Localization.Away (AdjoinRoot.mk Q.f Q.g)) (AdjoinRoot Q.f)).restrictScalars k))

end
end FanoThreefolds.PanelE.GenusSeven.Pentagon
