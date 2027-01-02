import RationalCurves.AmpleCutSupport
import MiyaokaMori.AlgebraicGeometry.Divisors.Effective.EffectiveCartierRestrictionSequence
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.ModulesFiniteTypeInstances
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.ModuleDualFunctor

/-! The two tail identities obtained by restricting to an actual cut.
No smoothness or reducedness of the cut is required. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 3600

variable (K : Type u) [Field K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable (hp : IsProjectiveOver K X) (T H : X.Modules) [T.IsLineBundle] [H.IsLineBundle]
    (ht : IsAmple T)

def restriction_iso (I : X.IdealSheafData) :
    (Scheme.Modules.pushforward I.subschemeι).obj
      ((Scheme.Modules.pullback I.subschemeι).obj (𝟙_ X.Modules)) ≅ cutModule I :=
  (Scheme.Modules.pushforward I.subschemeι).mapIso (pullbackUnitIso I.subschemeι)

theorem cut_sequence (D : EffectiveCartierDivisor X) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      S.X₁ = Scheme.Modules.tensor (𝟙_ X.Modules) (dual D.lineBundle) ∧
      S.X₂ = (𝟙_ X.Modules) ∧ S.X₃ =
        (Scheme.Modules.pushforward D.idealSheaf.subschemeι).obj
        ((Scheme.Modules.pullback D.idealSheaf.subschemeι).obj (𝟙_ X.Modules)) := by
  have : (𝟙_ X.Modules).IsLineBundle := inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsLineBundle
  obtain ⟨f,w,hs⟩ := D.exists_shortExact_restriction (𝟙_ X.Modules)
  exact ⟨ShortComplex.mk f _ w,hs,rfl,rfl,rfl⟩

theorem cut_additive (L : X.Modules) (D : EffectiveCartierDivisor X) (e : D.lineBundle ≅ L)
    (v : X.Modules → Tail)
    (iso : ∀ {A B : X.Modules}, (A ≅ B) → v A = v B)
    (add : ∀ S : ShortComplex X.Modules, S.ShortExact → S.X₁.IsCoherent → S.X₂.IsCoherent →
       v S.X₂ = v S.X₁ + v S.X₃) :
    v (𝟙_ X.Modules) = v (Scheme.Modules.tensor (𝟙_ X.Modules) (dual L)) +
      v (cutModule D.idealSheaf) := by
  obtain ⟨S,hS,h₁,h₂,h₃⟩ := cut_sequence D
  have := coherent_unit (X := X)
  have hcoh : S.X₁.IsCoherent := h₁.symm ▸ coherent_twist (dual D.lineBundle) (𝟙_ X.Modules)
  have h := add S hS hcoh (h₂.symm ▸ this)
  rw [h₁,h₂,h₃] at h
  let u : dual L ≅ dual D.lineBundle := moduleSheafDualIso e
  rw [iso (tensorCongrRightIso (𝟙_ X.Modules) u),← iso (restriction_iso D.idealSheaf)]
  exact h

include hp ht in
theorem sizes_cut (L : X.Modules) (D : EffectiveCartierDivisor X) (e : D.lineBundle ≅ L) :
    sizes K T (𝟙_ X.Modules) =
    sizes K T (Scheme.Modules.tensor (𝟙_ X.Modules) (dual L)) + sizes K T (cutModule D.idealSheaf) := by
  exact cut_additive L D e (sizes K T) (fun i => sizes_iso K T i)
    (fun _ hS _ _ => sizes_add K hp T ht hS)

include hp ht in
theorem cost_cut (L : X.Modules) (D : EffectiveCartierDivisor X) (e : D.lineBundle ≅ L) :
    cost K T H (𝟙_ X.Modules) =
    cost K T H (Scheme.Modules.tensor (𝟙_ X.Modules) (dual L)) + cost K T H (cutModule D.idealSheaf) := by
  exact cut_additive L D e (cost K T H) (fun i => cost_iso K T H i)
    (fun _ hS _ _ => cost_add K hp T H ht hS)

include hp ht in
theorem cost_on (D : EffectiveCartierDivisor X) (e : D.lineBundle ≅ H) :
    cost K T H (𝟙_ X.Modules) = sizes K T (cutModule D.idealSheaf) := by
  unfold cost
  rw [sizes_cut K hp T ht H D e,add_sub_cancel_left]

end
end RationalCurves.Positivity
