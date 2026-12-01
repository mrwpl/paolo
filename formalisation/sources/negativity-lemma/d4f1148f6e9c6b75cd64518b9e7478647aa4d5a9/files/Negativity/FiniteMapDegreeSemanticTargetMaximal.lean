import Negativity.FiniteMapDegreeSemanticImageCodim
import Negativity.FiniteMapDegreeSemanticNormalChart

/-! A codimension-one point on an integral curve is maximal in every
containing affine chart, as needed by the weighted fiber theorem. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem curve_affinePoint_prime_ne_bot_of_coheight_one
    (B : Scheme.{u}) [IsIntegral B]
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : U) (hy : coheight (y : B) = 1) :
    (hU.primeIdealOf y).asIdeal ≠ ⊥ := by
  intro hp
  have hg : genericPoint B ∈ U :=
    ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr
      (by simpa using (show U.carrier.Nonempty from
        let ⟨z⟩ := ‹Nonempty U›; ⟨z.1, z.2⟩))
  have hprime : hU.primeIdealOf y =
      hU.primeIdealOf ⟨genericPoint B, hg⟩ := by
    apply PrimeSpectrum.ext
    rw [hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    exact hp
  have hygen : (y : B) = genericPoint B := by
    have h := congrArg hU.fromSpec hprime
    simpa only [hU.fromSpec_primeIdealOf] using h
  exact (coheight_one_ne_genericPoint B y hy) hygen

theorem curve_affinePoint_isMaximal_of_coheight_one
    (B : Scheme.{u}) [IsIntegral B]
    (hB : Order.krullDim B = 1)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : U) (hy : coheight (y : B) = 1) :
    ((hU.primeIdealOf y).asIdeal).IsMaximal := by
  let R := Γ(B, U)
  letI : IsDomain R := IsIntegral.component_integral U
  letI : Ring.KrullDimLE 1 R := affineOpen_krullDimLE_one B hB U hU
  let p : Ideal R := (hU.primeIdealOf y).asIdeal
  have hp : p ≠ ⊥ := curve_affinePoint_prime_ne_bot_of_coheight_one B U hU y hy
  exact (hU.primeIdealOf y).isPrime.isMaximal_of_ne_bot hp

end Negativity
