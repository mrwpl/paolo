import Negativity.ExceptionalCycleIndexedProduct
import Negativity.NegativityReductionAffineCenter
import Negativity.AffinePointUnitCriterion
import Negativity.ExceptionalCycleMinimum
import Negativity.SurfaceExceptionalGenericFiber

/-! A nonzero affine base section can be chosen to vanish at every negative
coefficient center lying over the chosen target chart. The proof uses finite
Weil support and the actual generic-fiber uniqueness of a birational map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem exists_affineSection_nonzero_vanishing_on_finite_source_centers
    {Y X : Scheme.{u}} [IsIntegral X]
    (f : Y ⟶ X) (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Finset Y)
    (hsU : ∀ z : Y, z ∈ s → f.base z ∈ U)
    (hsng : ∀ z : Y, z ∈ s → f.base z ≠ genericPoint X) :
    ∃ g : Γ(X, U), g ≠ 0 ∧
      ∀ z : Y, ∀ hz : z ∈ s,
        ¬ IsUnit (X.presheaf.germ U (f.base z) (hsU z hz) g) := by
  classical
  let R := Γ(X, U)
  letI : IsDomain R := IsIntegral.component_integral U
  let I : Y → Ideal R := fun z =>
    if hzU : f.base z ∈ U then
      (hU.primeIdealOf ⟨f.base z, hzU⟩).asIdeal
    else ⊤
  have hI : ∀ z ∈ s, I z ≠ ⊥ := by
    intro z hz
    simpa [I, hsU z hz] using
      (affinePoint_prime_ne_bot_of_ne_genericPoint X U hU
        ⟨f.base z, hsU z hz⟩ (hsng z hz))
  obtain ⟨g, hg0, hg⟩ :=
    exists_nonzero_mem_all_finite_ideal_family s I hI
  refine ⟨g, hg0, ?_⟩
  intro z hz
  apply (mem_affinePointPrime_iff_not_isUnit_germ X U hU
    ⟨f.base z, hsU z hz⟩ g).mp
  simpa [I, hsU z hz] using hg z hz

theorem exists_affineSection_nonzero_vanishing_on_negative_centers
    {Y X : Scheme.{u}} [CompactSpace Y] [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    ∃ g : Γ(X, U), g ≠ 0 ∧
      ∀ z : Y, ∀ hzU : f.base z ∈ U,
        ((D : AlgebraicCycle Y ℚ) z) < 0 →
          ¬ IsUnit (X.presheaf.germ U (f.base z) hzU g) := by
  classical
  let s : Finset Y :=
    (negative_coefficient_support_finite D).toFinset.filter
      (fun z => f.base z ∈ U)
  have hsU : ∀ z ∈ s, f.base z ∈ U := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hsneg : ∀ z ∈ s, ((D : AlgebraicCycle Y ℚ) z) < 0 := by
    intro z hz
    exact (negative_coefficient_support_finite D).mem_toFinset.mp
      (Finset.mem_filter.mp hz).1
  have hsng : ∀ z ∈ s, f.base z ≠ genericPoint X := by
    intro z hz hgen
    have hzgen := birational_preimage_genericPoint_eq_genericPoint f hf z hgen
    exact (coheight_one_ne_genericPoint Y z
      (negative_coefficient_coheight_one D z (hsneg z hz))) hzgen
  obtain ⟨g, hg0, hg⟩ :=
    exists_affineSection_nonzero_vanishing_on_finite_source_centers
      f U hU s hsU hsng
  refine ⟨g, hg0, ?_⟩
  intro z hzU hzneg
  have hz : z ∈ s := Finset.mem_filter.mpr
    ⟨(negative_coefficient_support_finite D).mem_toFinset.mpr hzneg, hzU⟩
  exact hg z hz

end Negativity
