import FanoThreefolds.PanelBLinearSectionOpen

open AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB (projectiveAvoidanceOpen)

universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Existence
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R K E : Type u} [CommRing R] [Field K] [Field E]

/-- At any extension of the field of a tuple, the prime ideal downstairs
is still the kernel of the composite coefficient homomorphism. -/
theorem coeff_prime (φ : R →+* K) (ψ : K →+* E) :
    Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint K) =
      (⟨RingHom.ker (ψ.comp φ), RingHom.ker_isPrime _⟩ : PrimeSpectrum R) := by
  let z : PrimeSpectrum K := ⟨⊥,Ideal.isPrime_bot⟩
  rw [Subsingleton.elim (IsLocalRing.closedPoint K) z]
  apply PrimeSpectrum.ext
  ext x
  change φ x = 0 ↔ ψ (φ x) = 0
  exact (map_eq_zero_iff ψ ψ.injective).symm

private theorem coeff_membership (p : AlgebraicGeometry.Proj (polyGrading R 2)) (r : R) :
    r ∈ ((projToSpecCoeff R 2) p).asIdeal ↔ C r ∈ p.asHomogeneousIdeal := by
  change r ∈ (PrimeSpectrum.comap _ (AlgebraicGeometry.Proj.toSpecZero (polyGrading R 2) p)).asIdeal ↔ _
  rw [Stacks.AlgebraicGeometry.ProjToSpecZero.toSpecZero_apply]
  change ((DirectSum.decompose (polyGrading R 2) (C r)) 0 : MvPolynomial (Fin 3) R) ∈
      p.asHomogeneousIdeal ↔ _
  rw [DirectSum.decompose_of_mem_same (polyGrading R 2)
    ((MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ r))]

/-- The geometric direction of projective avoidance does not need a section
of the coefficient homomorphism. A nonzero common zero over E gives a point
of the closed projective incidence space above the original coefficient prime. -/
theorem no_geometric_zero {ι : Type*} (G : ι → MvPolynomial (Fin 3) R)
    (hom : ∀ i, ∃ d, (G i).IsHomogeneous d) (φ : R →+* K) (ψ : K →+* E)
    (good : Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint K) ∈
      projectiveAvoidanceOpen (n := 2) G) (t : Fin 3 → E)
    (root : ∀ i, eval t (MvPolynomial.map (ψ.comp φ) (G i)) = 0) : t = 0 := by
  classical
  rw [coeff_prime φ ψ] at good
  let q : PrimeSpectrum R := ⟨RingHom.ker (ψ.comp φ),RingHom.ker_isPrime _⟩
  change q ∉ (projToSpecCoeff R 2) '' ProjectiveSpectrum.zeroLocus (polyGrading R 2)
    (Set.range G) at good
  by_contra bad
  have nz : ∃ j, t j ≠ 0 := by
    by_contra! hz
    exact bad (funext hz)
  obtain ⟨j,hj⟩ := nz
  let ev : MvPolynomial (Fin 3) R →+* E := (eval t).comp (MvPolynomial.map (ψ.comp φ))
  let J := RingHom.ker ev
  let p : AlgebraicGeometry.Proj (polyGrading R 2) :=
    ⟨J.homogeneousCore (polyGrading R 2), (RingHom.ker_isPrime ev).homogeneousCore, by
      intro h
      have hm : X j ∈ J := (Ideal.toIdeal_homogeneousCore_le _ J)
        (h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
          (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R 2 j)))
      exact hj (by simpa [J,ev,RingHom.mem_ker] using hm)⟩
  apply good
  refine ⟨p,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨d,hd⟩ := hom i
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hd⟩ (RingHom.mem_ker.mpr (root i))
  · apply PrimeSpectrum.ext
    ext r
    rw [coeff_membership p r]
    change C r ∈ J.homogeneousCore (polyGrading R 2) ↔ (ψ.comp φ) r = 0
    have evC : ev (C r) = (ψ.comp φ) r := by
      change eval t (MvPolynomial.map (ψ.comp φ) (C r)) = (ψ.comp φ) r
      rw [MvPolynomial.map_C,eval_C]
    constructor
    · intro hr
      have h : C r ∈ J := (Ideal.toIdeal_homogeneousCore_le (polyGrading R 2) J) hr
      exact evC.symm.trans (RingHom.mem_ker.mp h)
    · intro hr
      exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨0,isHomogeneous_C _ r⟩
        (RingHom.mem_ker.mpr (evC.trans hr))

end
end FanoThreefolds.PanelE.GenusTwelve.Existence
