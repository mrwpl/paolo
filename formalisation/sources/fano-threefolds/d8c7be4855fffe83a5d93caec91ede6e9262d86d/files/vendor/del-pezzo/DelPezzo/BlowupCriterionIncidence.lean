import DelPezzo.BlowupCriterionPlaneNumbers
import DelPezzo.BlowupCriterionEquationPrimes
import DelPezzo.BlowupCriterionWeights
import DelPezzo.BlowupCriterionArithmetic

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped BigOperators

universe u

namespace DelPezzo.BlowupCriterion

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
local notation "P₂" => AlgebraicGeometry.Proj (polyGrading k 2)

/-- The integer multiplicity of an integral plane curve at an original marked point. -/
noncomputable abbrev planeMultiplicity (C : MMP.Mori.PrimeDivisor P₂) (p : P₂) : ℤ :=
  (C.multiplicityAt p).toNat

private theorem equation_order_bound (S : Finset P₂)
    (bound : ∀ C, ∑ p ∈ S, planeMultiplicity k C p < 3 * planePrimeDegree k C)
    {d : ℕ} (hd : 0 < d) (F : polyGrading k 2 d) (hF : (F : MvPolynomial (Fin 3) k) ≠ 0) :
    ∃ m : P₂ → ℕ, (∑ p ∈ S, m p) < 3*d ∧
      (∀ p ∈ (planeEquationIdeal k F).support, 1 ≤ m p) ∧
      (∀ p, (planeEquationIdeal k F).stalkIdeal p ≤ IsLocalRing.maximalIdeal ((P₂).presheaf.stalk p)^2 →
        2 ≤ m p) := by
  classical
  obtain ⟨a, ha, _, hclass, horder⟩ := exists_planeEquation_components k F hd hF
  let chi := (Stacks.PicardUFD.twistPicardAddEquiv k 2 (by decide)).symm
  let m (p : P₂) := a.sum fun C n => n * (C.multiplicityAt p).toNat
  have hc : (d : ℤ) = a.sum fun C n => (n : ℤ) * planePrimeDegree k C := by
    calc
      (d : ℤ) = chi (Stacks.PicardUFD.twistPicardHom k 2 d) :=
        ((Stacks.PicardUFD.twistPicardAddEquiv k 2 (by decide)).symm_apply_apply _).symm
      _ = chi (a.sum fun C n => n • planePrimeClass k C) := congrArg chi hclass
      _ = _ := by simp only [Finsupp.sum, map_sum, map_nsmul, nsmul_eq_mul, chi, planePrimeDegree]
  have hb := weighted_order_sum_lt S a ha (planePrimeDegree k) (fun C p => (C.multiplicityAt p).toNat) bound
  change (∑ p ∈ S, (m p : ℤ)) < 3 * a.sum (fun C n => (n : ℤ) * planePrimeDegree k C) at hb
  rw [← hc, ← Nat.cast_sum] at hb
  refine ⟨m, by exact_mod_cast hb, ?_, fun p h => (horder p 2).1 h⟩
  intro p hp
  apply (horder p 1).1
  rw [pow_one]
  exact (planeEquationIdeal k F).stalkIdeal_le_maximalIdeal_of_mem_support hp

/-- Strict positivity on the transforms of all integral plane primes excludes
all three forbidden equations. The argument counts every irreducible component
of a form with its scheme-theoretic multiplicity. -/
theorem generalPosition_of_planePrime_bound (S : Finset P₂)
    (bound : ∀ C, ∑ p ∈ S, planeMultiplicity k C p < 3 * planePrimeDegree k C) :
    PlaneGeneralPosition k S := by
  constructor
  · intro F hF T hT hcard through
    obtain ⟨m, hdeg, horder, _⟩ := equation_order_bound k S bound (by decide) F hF
    have c := card_le_sum_orders hT m fun p hp => horder p (through p hp)
    omega
  constructor
  · intro F hF T hT hcard through
    obtain ⟨m, hdeg, horder, _⟩ := equation_order_bound k S bound (by decide) F hF
    have c := card_le_sum_orders hT m fun p hp => horder p (through p hp)
    omega
  · intro hcard F hF through p hp double
    obtain ⟨m, hdeg, horder, htwo⟩ := equation_order_bound k S bound (by decide) F hF
    have c := card_lt_sum_orders m (fun q hq => horder q (through q hq)) hp (htwo p double)
    omega

/-- The adjunction bound on an integral plane curve excludes nonpositive
anticanonical degree under the three literal incidence conditions. -/
theorem planePrime_bound_of_generalPosition (S : Finset P₂) (hc : S.card ≤ 8)
    (gp : PlaneGeneralPosition k S) (C : MMP.Mori.PrimeDivisor P₂)
    (hg : ∑ p ∈ S, planeMultiplicity k C p * (planeMultiplicity k C p - 1) ≤
      (planePrimeDegree k C - 1) * (planePrimeDegree k C - 2)) :
    ∑ p ∈ S, planeMultiplicity k C p < 3 * planePrimeDegree k C := by
  classical
  by_contra! hbad
  obtain ⟨d, hd, F, hF, he, hD⟩ := exists_planePrime_equation k C
  have hdeg := planePrimeDegree_eq_of_class k C hD
  have pos : 1 ≤ planePrimeDegree k C := by omega
  have through (p : P₂) (h : 0 < planeMultiplicity k C p) : p ∈ (planeEquationIdeal k F).support := by
    rw [← he]
    exact mem_support_of_prime_multiplicity_pos k C p (by exact_mod_cast h)
  have bound := classify_plane_curve_multiplicities S (planePrimeDegree k C) (planeMultiplicity k C)
    hc pos (fun p _ => Int.ofNat_zero_le _) hbad hg
  rcases bound with ⟨h, T, ht, hcard, hm⟩ | ⟨h, T, ht, hcard, hm⟩ | ⟨h, hcard, p, hp, hdbl, hrest⟩
  · obtain rfl : d = 1 := by omega
    exact gp.1 F hF T ht hcard fun q hq => through q (by rw [hm q hq]; decide)
  · obtain rfl : d = 2 := by omega
    exact gp.2.1 F hF T ht hcard fun q hq => through q (by rw [hm q hq]; decide)
  · obtain rfl : d = 3 := by omega
    have hall (q) (hq : q ∈ S) : q ∈ (planeEquationIdeal k F).support := by
      apply through
      by_cases hqp : q = p
      · subst q; omega
      · have := hrest q hq hqp; omega
    apply gp.2.2 hcard F hF hall p hp
    rw [← he, prime_stalk_le_pow_iff k C p 2]
    change ((C.multiplicityAt p).toNat : ℤ) = 2 at hdbl
    omega

end DelPezzo.BlowupCriterion
