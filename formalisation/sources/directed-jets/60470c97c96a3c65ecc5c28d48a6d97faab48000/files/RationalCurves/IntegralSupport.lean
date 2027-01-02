import RationalCurves.SubsheafOfPushforward

/-! Reduction of higher vanishing with fixed closed support to
coherent sheaves on reduced integral closed subschemes. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem reduce_support {X : Scheme.{u}} [IsNoetherian X] (T : Set X)
    (P : X.Modules → Prop)
    (hzero : ∀ F : X.Modules, F.IsCoherent → IsZero F → P F)
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₁ → P S.X₃ → P S.X₂))
    (hgen : ∀ ξ ∈ T, ∀ M : (X.pointClosure ξ).Modules, M.IsCoherent →
      ∀ G : X.Modules, ((Scheme.Modules.pushforward (X.pointClosureι ξ)).obj M ≅ G) → P G)
    (F : X.Modules) [F.IsCoherent] (hF : F.support ⊆ T) : P F := by
  refine devissage T P hzero (fun S hS h₁ h₂ h₃ _ _ _ => hext S hS h₁ h₂ h₃) ?_ F hF
  intro ξ hξ G hG j hj
  let i := X.pointClosureι ξ
  obtain ⟨e⟩ := sub_push i (SheafOfModules.unit (X.pointClosure ξ).ringCatSheaf) G j
  exact hgen ξ hξ _ (isCoherent_pullback i G) G e

end
end RationalCurves.Positivity
