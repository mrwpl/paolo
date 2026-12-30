import RationalCurves.ParameterData

/-! Projection of a polynomial solution. The second projection at 0
is the prescribed point, by the diagonal section. -/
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

theorem projectivize [IsProper (overField K X)]
    (b : ℕ) (x : X) (h : A.Through b x) :
    ∃ T : A.Parametrization, T.b = b ∧
      ∀ t, T.φ (Extension.inclusion T.p (T.o t)) = x := by
  obtain ⟨α,hα,hx,Q,hQ⟩ := h
  obtain ⟨p,hp,o,ho,β,h₁,h₀,hβ⟩ := A.polynomial_lift α Q hα hQ
  obtain ⟨φ,he,hf⟩ := Extension.parameter p hp _
    (A.parameter_over α hα p β h₁)
  refine ⟨⟨b,α,hα,Q,hQ,p,hp,o,ho,β,h₁,h₀,hβ,φ,he,hf⟩,rfl,?_⟩
  intro t
  change (o ≫ Extension.inclusion p ≫ φ) t = x
  rw [he,← Category.assoc,h₀,Category.assoc,seed_right,Category.comp_id,hx]

end Data.Chart
end
end RationalCurves.Cone
