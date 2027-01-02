import RationalCurves.IntegralSupport

/-! Test reduction to the integral scheme with carrier the closure
of a point, with both exact-sequence directions stated separately. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem coherent_reduction_expanded {X : Scheme.{u}} [IsNoetherian X] (T : Set X)
    (P : X.Modules → Prop)
    (hz : ∀ F : X.Modules, F.IsCoherent → IsZero F → P F)
    (hq : ∀ S : ShortComplex X.Modules, S.ShortExact → S.X₁.IsCoherent →
      S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₂ → P S.X₃)
    (he : ∀ S : ShortComplex X.Modules, S.ShortExact → S.X₁.IsCoherent →
      S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    (h : ∀ x ∈ T,
      let I := Scheme.IdealSheafData.vanishingIdeal
          (⟨closure {x}, isClosed_closure⟩ : TopologicalSpace.Closeds X)
      ∀ M : I.subscheme.Modules, M.IsCoherent →
        ∀ L : X.Modules, ((Scheme.Modules.pushforward I.subschemeι).obj M ≅ L) → P L)
    (F : X.Modules) [F.IsCoherent] (hF : F.support ⊆ T) : P F :=
  Positivity.reduce_support T P hz (fun S e a b c =>
    ⟨hq S e a b c,he S e a b c⟩) h F hF

#check Positivity.reduce_support
#check coherent_reduction_expanded
#print axioms Positivity.devissage
#print axioms Positivity.sub_annihilated
#print axioms Positivity.sub_push
#print axioms Positivity.reduce_support
#print axioms coherent_reduction_expanded

end
end RationalCurves
