import RationalCurves.JetAlgebra.GeometricEndpoint

/-! Independently written endpoint: the statement below does not hide the
general-image open, closed-point incidence, integral image curve, or original
complex constants behind the target definitions. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem bendAndBreak_jetAlgebra_expanded
    (X : SmoothProjectiveVariety ℂ) (C : SmoothProjectiveCurve ℂ)
    (f : C.toScheme ⟶ X.toScheme) [f.IsOver (Spec (CommRingCat.of ℂ))]
    (D : CartierDivisor X.toVariety) (hD : CartierDivisor.IsCanonical X D)
    (hn : ∃ c c', f c ≠ f c')
    (hd : 0 < intersectionNumber X (-D) (curveCycleClassPushforward f)) :
    IsIntegral f.image ∧ ∃ U : f.image.Opens, Nonempty U ∧
      ∀ x ∈ U, IsClosed ({x} : Set f.image) →
        ∃ Γ : IntegralCurve ℂ X.toScheme,
          (∃ e : Γ.carrier.functionField ≃+* RatFunc ℂ,
            ∀ a : ℂ, e
              (haveI : Nonempty (⊤ : Γ.carrier.Opens) := ⟨⟨genericPoint Γ.carrier,trivial⟩⟩
               Γ.carrier.germToFunctionField ⊤
                (((Γ.carrier ↘ Spec (CommRingCat.of ℂ)).appLE ⊤ ⊤ le_top).hom
                  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom a))) =
                algebraMap ℂ (RatFunc ℂ) a) ∧
          ∃ y : Γ.carrier, Γ.ι y = f.imageι x := by
  exact bendAndBreak_jetAlgebra X C f D hD hn hd

end
end RationalCurves.JetAlgebra
