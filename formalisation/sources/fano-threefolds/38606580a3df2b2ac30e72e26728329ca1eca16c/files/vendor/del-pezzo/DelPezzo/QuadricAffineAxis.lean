import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Spectrum.Prime.Topology

open MvPolynomial

universe u

namespace DelPezzo.QuadricAffine

/-- Removing the origin from either coordinate axis leaves a dense subset of that axis. -/
theorem closure_punctured_axis (k : Type u) [Field k] (i j : Fin 2) (hij : i ≠ j) :
    closure (PrimeSpectrum.zeroLocus ({X i} : Set (MvPolynomial (Fin 2) k)) ∩
      (PrimeSpectrum.basicOpen (X j : MvPolynomial (Fin 2) k) :
        Set (PrimeSpectrum (MvPolynomial (Fin 2) k)))) =
      PrimeSpectrum.zeroLocus ({X i} : Set (MvPolynomial (Fin 2) k)) := by
  let g : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
    ⟨Ideal.span {X i}, (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero i)).2
      (MvPolynomial.X_prime (i := i))⟩
  have haxis : g ∈ PrimeSpectrum.zeroLocus ({X i} : Set (MvPolynomial (Fin 2) k)) :=
    (PrimeSpectrum.mem_zeroLocus _ _).2 Ideal.subset_span
  have hother : g ∈ PrimeSpectrum.basicOpen (X j : MvPolynomial (Fin 2) k) := by
    apply (PrimeSpectrum.mem_basicOpen _ _).2
    intro h
    exact hij (MvPolynomial.X_dvd_X.mp (Ideal.mem_span_singleton.mp h))
  have hg : closure ({g} : Set (PrimeSpectrum (MvPolynomial (Fin 2) k))) =
      PrimeSpectrum.zeroLocus ({X i} : Set (MvPolynomial (Fin 2) k)) :=
    (PrimeSpectrum.closure_singleton g).trans (PrimeSpectrum.zeroLocus_span _)
  apply Set.Subset.antisymm
  · exact closure_minimal Set.inter_subset_left (PrimeSpectrum.isClosed_zeroLocus _)
  · exact hg.symm.le.trans
      (closure_mono (Set.singleton_subset_iff.mpr ⟨haxis, hother⟩))

end DelPezzo.QuadricAffine
