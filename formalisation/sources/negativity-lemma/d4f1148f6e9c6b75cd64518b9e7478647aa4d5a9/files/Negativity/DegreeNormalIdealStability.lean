import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
The determinant-trick half of the normal-domain height-one intersection
argument: a fraction stabilizing a nonzero finite ideal is integral and
therefore already in a normal domain. This is the precise step used when
excluding embedded primes of a principal ideal.
-/

namespace Negativity

theorem fraction_mem_of_stabilizes_nonzero_ideal
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R]
    (I : Ideal R) (a : R) (ha : a ∈ I) (ha0 : a ≠ 0)
    (x : FractionRing R)
    (hx : ∀ y ∈ Submodule.map (Algebra.linearMap R (FractionRing R)) I,
      x * y ∈ Submodule.map (Algebra.linearMap R (FractionRing R)) I) :
    ∃ r : R, algebraMap R (FractionRing R) r = x := by
  let M := Submodule.map (Algebra.linearMap R (FractionRing R)) I
  have hM : M ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨algebraMap R (FractionRing R) a, ⟨a, ha, rfl⟩, ?_⟩
    exact (IsFractionRing.to_map_eq_zero_iff (K := FractionRing R)).not.mpr ha0
  have hMfg : M.FG := by
    apply Submodule.FG.map
    exact IsNoetherian.noetherian I
  have hint : IsIntegral R x :=
    isIntegral_of_smul_mem_submodule M hM hMfg x hx
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hint

end Negativity
