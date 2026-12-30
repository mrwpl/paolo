import RationalCurves.ParameterChart

/-! Shrink the polynomial line at the origin. -/
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

abbrev origin (K : Type u) [Field K] : Spec (CommRingCat.of K) ⟶ Line K :=
  Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := K)))

theorem near_zero {K : Type u} [Field K] (U : (Line K).Opens)
    (hU : ∀ z, origin K z ∈ U) :
    ∃ p : Polynomial K, p ≠ 0 ∧ (∀ y, onLine p y ∈ U) ∧
      ∃ o : Spec (CommRingCat.of K) ⟶ patch p, o ≫ onLine p = origin K := by
  let z : Spec (CommRingCat.of K) := (⊥ : PrimeSpectrum K)
  have h : (origin K z : PrimeSpectrum (Polynomial K)) ∈ (U : Set (Line K)) := hU z
  obtain ⟨_,⟨_,⟨p,rfl⟩,rfl⟩,hp,hpU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h U.isOpen
  have e : Set.range (onLine p) =
      (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum (Polynomial K))) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away p) p
  have ho : Set.range (origin K) ⊆ Set.range (onLine p) := by
    rw [e]
    rintro _ ⟨x,rfl⟩
    rwa [Subsingleton.elim x z]
  refine ⟨p,?_,fun y => hpU (by rw [← e]; exact Set.mem_range_self y),
    IsOpenImmersion.lift _ _ ho,IsOpenImmersion.lift_fac _ _ _⟩
  intro he
  subst p
  simp at hp

end
end RationalCurves.Extension
