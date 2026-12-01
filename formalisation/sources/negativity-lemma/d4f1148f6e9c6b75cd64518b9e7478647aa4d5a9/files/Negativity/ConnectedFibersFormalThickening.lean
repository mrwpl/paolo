import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
The actual infinitesimal neighborhoods of a closed fiber over an affine base.  The first
projection is the structure morphism to the source scheme.  All neighborhoods have the
same underlying support, although their structure sheaves differ.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Negativity


universe u

variable (R : Type u) [CommRing R] (I : Ideal R)

/-- The closed subscheme of `Spec R` cut out by `I ^ (n+1)`. -/
noncomputable def infinitesimalBase (n : ℕ) : Scheme.{u} :=
  Spec (.of (R ⧸ I ^ (n + 1)))

/-- The inclusion of an affine infinitesimal neighborhood. -/
noncomputable def infinitesimalBaseMap (n : ℕ) : infinitesimalBase R I n ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))))

/-- The `n`th infinitesimal neighborhood of the fiber of `f` over `V(I)`. -/
noncomputable def infinitesimalFiber {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (n : ℕ) : Scheme.{u} :=
  pullback f (infinitesimalBaseMap R I n)

/-- The inclusion of the `n`th infinitesimal neighborhood into `X`. -/
noncomputable def infinitesimalFiberMap {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (n : ℕ) :
    infinitesimalFiber R I f n ⟶ X :=
  pullback.fst f (infinitesimalBaseMap R I n)

theorem range_infinitesimalBaseMap (n : ℕ) :
    Set.range (infinitesimalBaseMap R I n) = PrimeSpectrum.zeroLocus (I : Set R) := by
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I ^ (n + 1)))) = _
  rw [range_comap_of_surjective (R ⧸ I ^ (n + 1)) (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective]
  rw [Ideal.mk_ker, PrimeSpectrum.zeroLocus_pow I (by omega)]

theorem range_infinitesimalFiberMap {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (n : ℕ) :
    Set.range (infinitesimalFiberMap R I f n) =
      f ⁻¹' PrimeSpectrum.zeroLocus (I : Set R) := by
  change Set.range (pullback.fst f (infinitesimalBaseMap R I n)) = _
  rw [Scheme.Pullback.range_fst, range_infinitesimalBaseMap]

end Negativity
