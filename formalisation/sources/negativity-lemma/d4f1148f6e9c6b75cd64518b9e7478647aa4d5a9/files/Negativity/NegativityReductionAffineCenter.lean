import Negativity.FiniteMapDegreeSemanticTargetMaximal

/-! A nongeneric point of an affine open in an integral scheme has a nonzero
prime ideal in its affine section ring. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem affinePoint_prime_ne_bot_of_ne_genericPoint
    (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) (hx : (x : X) ≠ genericPoint X) :
    (hU.primeIdealOf x).asIdeal ≠ ⊥ := by
  intro hp
  have hg : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
      (by simpa using (show U.carrier.Nonempty from
        let ⟨z⟩ := ‹Nonempty U›; ⟨z.1, z.2⟩))
  have hprime : hU.primeIdealOf x =
      hU.primeIdealOf ⟨genericPoint X, hg⟩ := by
    apply PrimeSpectrum.ext
    rw [hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    exact hp
  exact hx (by
    have h := congrArg hU.fromSpec hprime
    simpa only [hU.fromSpec_primeIdealOf] using h)

end Negativity
