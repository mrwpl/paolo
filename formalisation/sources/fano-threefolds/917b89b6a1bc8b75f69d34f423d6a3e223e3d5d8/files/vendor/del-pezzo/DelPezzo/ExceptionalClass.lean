import DelPezzo.ExceptionalClassPicard
import DelPezzo.ExceptionalClassPrimes
import DelPezzo.ExceptionalClassRiemannRoch
import DelPezzo.Cohomology

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u
namespace DelPezzo

/-- Book Proposition 2.20 over the given field, including uniqueness among all integral primes
whose divisorial sheaf represents the specified Picard class. -/
theorem exceptionalClassStatement_proved : ExceptionalClassStatement.{u} := by
  intro k _ _ _ X s hX
  letI : IsProjectiveVariety k s := hX.1
  letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
  letI : IsIntegral X := hX.1.toIsVariety.toIsIntegral
  letI : Smooth s := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  let sm := (MMP.Mori.isSmoothScheme_iff s).2 hX.2.1
  let cl := surfaceDivisorClass s sm
  let ω := surfaceCanonicalClass s sm hX.2.2
  let b := surfacePicardForm s hX.2.2.le
  let prime := fun P : MMP.Mori.PrimeDivisor X => (Finsupp.single P 1 : Divisor X)
  change HasAmpleAnticanonicalDivisor s → ∀ d : Stacks.Picard.ofScheme X,
    ((∃ P, cl (prime P) = d ∧ MMP.Mori.IsMinusOneCurve s P) ↔ b d d = -1 ∧ b ω d = -1) ∧
    ∀ P Q, cl (prime P) = d → MMP.Mori.IsMinusOneCurve s P → cl (prime Q) = d → Q = P
  intro ample d
  let A : CastelnuovoSurface k := ⟨X, s, hX,
    (cohomologyStatement_proved k X s hX ample).1 1 (by decide),
    bicanonicalVanishingStatement_proved k X s hX ample⟩
  obtain ⟨K, hK, c, amp⟩ := ample
  have canonical : cl K = ω := surfaceDivisorClass_canonical s sm hX.2.2 hK
  have pair (F G : Divisor X) : b (cl F) (cl G) = A.divisorPair F G :=
    A.surfacePicardForm_divisors F G
  have mixed (F : Divisor X) : b ω (cl F) = A.divisorPair F K := by
    rw [← canonical, pair, A.divisorPair_comm]
  have criterion (P : MMP.Mori.PrimeDivisor X) : MMP.Mori.IsMinusOneCurve s P ↔
      b (cl (prime P)) (cl (prime P)) = -1 ∧ b ω (cl (prime P)) = -1 := by
    rw [pair, mixed]
    exact A.isMinusOneCurve_iff_divisorPairs K hK P
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨P, hP, hminus⟩
    rw [← hP]
    exact (criterion P).1 hminus
  · intro numerical
    obtain ⟨F, hF⟩ := surfaceDivisorClass_surjective s sm d
    change cl F = d at hF
    rw [← hF] at numerical ⊢
    rw [pair, mixed] at numerical
    obtain ⟨Z, hz, hZF⟩ :=
      A.exists_effective_of_exceptional_numbers K hK c amp F numerical.1 numerical.2
    have hZ : A.divisorPair Z K = -1 :=
      (A.divisorPair_eq_of_linearlyEquivalent hZF K).trans numerical.2
    obtain ⟨P, hP⟩ := A.exists_reduced_prime_of_anticanonical_degree_one K Z
      (A.primeDegree_neg_of_ample_neg K c amp) hz hZ
    have classP : cl (prime P) = cl F :=
      (congrArg cl hP).symm.trans ((surfaceDivisorClass_eq_iff_linearlyEquivalent s sm Z F).2 hZF)
    refine ⟨P, classP, (criterion P).2 ?_⟩
    rwa [classP, pair, mixed]
  · intro P Q hP hminus hQ
    by_contra distinct
    have nonneg := A.divisorPair_distinct_primes_nonneg Q P distinct
    have neg : A.divisorPair (prime Q) (prime P) = -1 := calc
      A.divisorPair (prime Q) (prime P) = b (cl (prime Q)) (cl (prime P)) := (pair _ _).symm
      _ = b (cl (prime P)) (cl (prime P)) :=
        congrArg (fun v => b v (cl (prime P))) (hQ.trans hP.symm)
      _ = -1 := ((criterion P).1 hminus).1
    exact (not_lt_of_ge nonneg) (show A.divisorPair (prime Q) (prime P) < 0 by omega)

end DelPezzo
