import Negativity.NegativityReductionQuasiFiniteLocalIso
import Negativity.PushforwardSemanticLocalCodim

/-! If one point over x has a codimension jump, no point of the fiber over
x can be quasi-finite: a quasi-finite point would make the whole proper
birational map an isomorphism above a neighborhood of x. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem birational_not_quasiFiniteAt_in_codimJump_fiber
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y₀ : Y) (hjump : coheight y₀ ≠ coheight (f.base y₀))
    (z : Y) (hz : f.base z = f.base y₀) :
    ¬ f.QuasiFiniteAt z := by
  intro hzqf
  obtain ⟨V, hzV, hIso⟩ :=
    birational_isIso_near_quasiFinite_point hnormalX f hf z hzqf
  letI : IsIso (f ∣_ V) := hIso
  have hyV : f.base y₀ ∈ V := hz ▸ hzV
  exact hjump (coheight_eq_of_isIso_morphismRestrict f V y₀ hyV)

theorem birational_not_quasiFiniteAt_in_exceptional_prime_fiber
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y₀ : Y) (hy₀ : coheight y₀ = 1)
    (hex : coheight (f.base y₀) ≠ 1)
    (z : Y) (hz : f.base z = f.base y₀) :
    ¬ f.QuasiFiniteAt z := by
  apply birational_not_quasiFiniteAt_in_codimJump_fiber hnormalX f hf y₀
    (by intro heq; exact hex (heq.symm.trans hy₀)) z hz

end Negativity
