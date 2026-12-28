import RationalCurves.TwoDenominators
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Prime.Lemmas

/-! Coprime powers of two different variables clear the
denominators, even if the base domain is not factorial. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.WeightedJets.ProjTwisting Opposite HomogeneousLocalization
universe u
namespace RationalCurves.ProjectiveSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3100

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {m : ℕ} {f g : A}

universe v
variable {R : Type u} [CommRing R] [IsDomain R] {I : Type v}

theorem separate_X (e : A ≃+* MvPolynomial I R) (i j : I) (hne : i ≠ j) (b c : ℕ) :
    Separates (e.symm (MvPolynomial.X i) ^ b) (e.symm (MvPolynomial.X j) ^ c) := by
  intro n l a h
  have hp : Prime (MvPolynomial.X i : MvPolynomial I R) := MvPolynomial.X_prime
  have hu : ¬ (MvPolynomial.X i : MvPolynomial I R) ∣ MvPolynomial.X j ^ (c*l) :=
    fun he => hne (MvPolynomial.X_dvd_X.mp (hp.dvd_of_dvd_pow he))
  have hd := map_dvd e h
  simp only [map_pow,map_mul,e.apply_symm_apply,← pow_mul] at hd
  have ha := map_dvd e.symm (hp.pow_dvd_of_dvd_mul_left (b*n) hu hd)
  simpa only [map_pow,pow_mul,e.symm_apply_apply] using ha

theorem has_pair (w : I → ℕ) (e : A ≃+* MvPolynomial I R)
    (he : ∀ d a, a ∈ 𝒜 d ↔ (e a).IsWeightedHomogeneous w d)
    (i j : I) (hne : i ≠ j) (h : ∀ j, w j ∣ m) :
    ∃ f g : A, f ∈ 𝒜 m ∧ g ∈ 𝒜 m ∧ f ≠ 0 ∧ g ≠ 0 ∧ Separates f g := by
  have aux (t : I) : ∃ l : ℕ, e.symm (MvPolynomial.X t) ^ l ∈ 𝒜 m ∧
      e.symm (MvPolynomial.X t) ^ l ≠ 0 := by
    obtain ⟨l,hl⟩ := h t
    refine ⟨l,?_,?_⟩
    · have ht : e.symm (MvPolynomial.X t) ∈ 𝒜 (w t) :=
        (he _ _).mpr (by rw [e.apply_symm_apply]; exact MvPolynomial.isWeightedHomogeneous_X _ w t)
      rw [hl,mul_comm,← smul_eq_mul]
      exact SetLike.pow_mem_graded l ht
    · intro hz
      have := congrArg e hz
      rw [map_pow,e.apply_symm_apply,map_zero] at this
      exact pow_ne_zero l (MvPolynomial.X_ne_zero t) this
  obtain ⟨b,hb,nb⟩ := aux i
  obtain ⟨c,hc,nc⟩ := aux j
  exact ⟨_,_,hb,hc,nb,nc,separate_X e i j hne b c⟩

end
end RationalCurves.ProjectiveSections
