import FanoThreefolds.QuadricsProposal
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped Pointwise

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- Divisibility in the polynomial ring expressing regularity of the second equation
modulo the first, including when the first form is reducible. -/
theorem quadrics_pair_cancel {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) :
    (F : MvPolynomial (Fin 6) k) ≠ 0 ∧
    ∀ a : MvPolynomial (Fin 6) k, (F : MvPolynomial (Fin 6) k) ∣ G.val * a → F.val ∣ a := by
  let R := MvPolynomial (Fin 6) k
  have pair := (RingTheory.Sequence.isRegular_cons_iff R F.val [G.val]).mp reg
  have second := ((RingTheory.Sequence.isRegular_cons_iff (QuotSMulTop F.val R) G.val []).mp pair.2).1
  have span : (F.val : R) • (⊤ : Ideal R) = Ideal.span {(F.val : R)} := by
    simp [← Submodule.ideal_span_singleton_smul]
  refine ⟨fun h => ?_, ?_⟩
  · have hz : F.val • (1 : R) = F.val • (0 : R) := by rw [h]; simp
    exact one_ne_zero (pair.1 hz)
  intro a ha
  apply Ideal.mem_span_singleton.mp
  rw [← span]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp second a
  rw [span]
  exact Ideal.mem_span_singleton.mpr ha

/-- Setting a coordinate equal to one preserves cancellation modulo the first form.
Both chart polynomials are written as homogeneous fractions. Clearing their
denominators lets us use the given polynomial regular sequence before setting the
coordinate to one. -/
theorem quadrics_dehom_cancel {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) (i : Fin 6) (a : MvPolynomial (Fin 5) k) :
    dehomCoeff k i F ∣ dehomCoeff k i G * a → dehomCoeff k i F ∣ a := by
  rintro ⟨b, hab⟩
  let gr := MvPolynomial.homogeneousSubmodule (Fin 6) k
  let x := MvPolynomial.X (R := k) i
  have hx : x ∈ gr 1 := X_mem_degree_one k i
  let e := chartRingEquiv k i
  obtain ⟨na, A, hA, ea⟩ := HomogeneousLocalization.Away.mk_surjective gr hx (e a)
  obtain ⟨nb, B, hB, eb⟩ := HomogeneousLocalization.Away.mk_surjective gr hx (e b)
  have aeq : dehomCoeff k i A = a :=
    e.injective ((chartRingEquiv_dehomCoeff k i na A hA).trans ea)
  have ff : e (dehomCoeff k i F) = HomogeneousLocalization.Away.mk gr hx 2 F F.2 :=
    chartRingEquiv_dehomCoeff k i 2 F F.2
  have gg : e (dehomCoeff k i G) = HomogeneousLocalization.Away.mk gr hx 2 G G.2 :=
    chartRingEquiv_dehomCoeff k i 2 G G.2
  have frac : e (dehomCoeff k i G) * e a = e (dehomCoeff k i F) * e b := by
    simpa only [map_mul] using congrArg e hab
  rw [ff, gg, ← ea, ← eb] at frac
  have loc := congrArg (fun z : HomogeneousLocalization.Away gr x => z.val) frac
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul] at loc
  obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp loc)
  change c.val * ((x ^ 2 * x ^ nb) * (G.val * A)) =
    c.val * ((x ^ 2 * x ^ na) * (F.val * B)) at hc
  have dvd : F.val ∣ G.val * (c.val * (x ^ 2 * x ^ nb) * A) :=
    ⟨c.val * (x ^ 2 * x ^ na) * B, by linear_combination hc⟩
  obtain ⟨v, hv⟩ := (quadrics_pair_cancel F G reg).2 _ dvd
  obtain ⟨m, hm⟩ := c.property
  have xone : dehomCoeff k i x = 1 := by simp [x, dehomCoeff_eq_aeval]
  refine ⟨dehomCoeff k i v, ?_⟩
  simpa only [← hm, map_mul, map_pow, xone, one_pow, one_mul, aeq] using
    congrArg (dehomCoeff k i) hv

end FanoThreefolds
