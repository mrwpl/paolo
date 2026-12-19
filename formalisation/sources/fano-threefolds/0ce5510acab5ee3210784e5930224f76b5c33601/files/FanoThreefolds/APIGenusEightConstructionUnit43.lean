import FanoThreefolds.APIGenusEightConstructionUnit26
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

open Polynomial
namespace FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
noncomputable section
variable (k : Type*) [Field k]
def poly : k[X] := X^14 + C 3 * X^7 + 1
abbrev B := AdjoinRoot (poly k)
abbrev root := AdjoinRoot.root (poly k)
theorem eval_poly {S : Type*} [CommRing S] [Algebra k S] (t : S) : Polynomial.aeval t (poly k) = equation t := by simp [poly,equation,map_ofNat]
theorem root_eqn : equation (root k)=0 := by rw [←eval_poly k]; exact AdjoinRoot.eval₂_root (poly k)

theorem monic_poly : (poly k).Monic := by unfold poly; monicity!
theorem rank_B : Module.finrank k (B k) = 14 := by
  rw [(AdjoinRoot.powerBasis' (monic_poly k)).finrank,AdjoinRoot.powerBasis'_dim]; unfold poly; compute_degree!

variable [CharZero k]
theorem etale_B : Algebra.Etale k (B k) := by
  let x := (X : k[X])
  let a := C (35 : k)⁻¹ * (35+42*x^7)
  let b := C (35 : k)⁻¹ * (-3*x^7-7)*x
  have der : (poly k).derivative = 14*x^13 + 21*x^6 := by norm_num [poly,x,Polynomial.derivative_mul,Polynomial.derivative_pow, C_ofNat] <;> ring
  have hab : a*(poly k)+b*(poly k).derivative = 1 := by
    rw [der]; change a*(x^14 + C 3 * x^7 + 1)+b*(14*x^13+21*x^6)=1
    have hc : C (35:k)⁻¹ * 35 = (1 : k[X]) := by rw [←C_ofNat,←map_mul,inv_mul_cancel₀ (by norm_num),map_one]
    dsimp only [a,b]; rw [C_ofNat]; linear_combination hc
  let P : StandardEtalePair k := { f := poly k, monic_f := monic_poly k, g := 1, cond := ⟨b,a,0,by simpa [mul_comm, add_comm] using hab⟩ }
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by change IsUnit (AdjoinRoot.mk (poly k) 1); simp
  letI : IsLocalization.Away (AdjoinRoot.mk P.f P.g) (B k) := IsLocalization.away_of_isUnit_of_bijective _ hu Function.bijective_id
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans ((IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk P.f P.g)) (Localization.Away (AdjoinRoot.mk P.f P.g)) (B k)).restrictScalars k))
end
end FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
