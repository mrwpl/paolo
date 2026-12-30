import RationalCurves.RationalImageField

/-! For a general closed point, the resulting rational curve contains
that point. Keep the parametrization to use its exact Pfaffian identities. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open AffinePoint Extension
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)


variable [IsProper (overField K X)]

theorem through_rational (b : ℕ) (x : X) (h : A.Through b x) :
    ∃ T : A.Parametrization, T.b = b ∧ IsRational K T.curve ∧
      x ∈ Set.range T.curve.ι := by
  obtain ⟨T,he,hx⟩ := A.projectivize b x h
  refine ⟨T,he,T.rational,?_⟩
  rw [T.range]
  exact ⟨_,hx (⊥ : PrimeSpectrum K)⟩

end Data.Chart
end
end RationalCurves.Cone
