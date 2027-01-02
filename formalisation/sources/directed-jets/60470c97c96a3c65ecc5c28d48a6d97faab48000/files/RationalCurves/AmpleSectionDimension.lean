import RationalCurves.TrivialAmpleDimension
import MiyaokaMori.AlgebraicGeometry.Divisors.Effective.EffectiveCartierDimensionAndFrame
import MiyaokaMori.AlgebraicGeometry.Divisors.Effective.EffectiveCartierOfSection
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.NonzeroSectionRegular

/-! Nonempty cuts by regular sections of ample lines on projective
integral schemes of positive dimension. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable [IsIntegral X]

theorem cut_nonempty (D : EffectiveCartierDivisor X) (h : D.idealSheaf ≠ ⊤) :
    Nonempty D.idealSheaf.subscheme := by
  have he : (D.idealSheaf.support : Set X) ≠ ∅ := by
    intro e
    exact h (D.idealSheaf.support_eq_bot_iff.mp (TopologicalSpace.Closeds.ext e))
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr he
  rw [← D.idealSheaf.range_subschemeι] at hx
  obtain ⟨z,_⟩ := hx
  exact ⟨z⟩

theorem divisor_dimension (hp : IsProjectiveOver K X) {d : ℕ}
    (hd : topologicalKrullDim X = ((d+1 : ℕ) : WithBot ℕ∞))
    (D : EffectiveCartierDivisor X) (h : D.idealSheaf ≠ ⊤) :
    topologicalKrullDim D.idealSheaf.subscheme = d := by
  have := ((isProjectiveOver_iff_isProper_and_isAmple K X).mp hp).1
  have hx : IsProperOver K X := this
  have hd' : X.dimension = d+1 := by
    suffices ∀ n : ℕ, topologicalKrullDim X = n → X.dimension = n from this _ hd
    intro n hn
    unfold Scheme.dimension
    rw [hn]
    simp
  have hc := D.toScheme_dimension_eq hx hd' h
  have := cut_nonempty D h
  letI : D.idealSheaf.subscheme.Over (Spec (CommRingCat.of K)) :=
    ⟨D.idealSheaf.subschemeι ≫ (X ↘ Spec (CommRingCat.of K))⟩
  have hq : IsProperOver K D.idealSheaf.subscheme :=
    (inferInstance : IsProper (D.idealSheaf.subschemeι ≫ (X ↘ Spec (CommRingCat.of K))))
  exact (D.idealSheaf.subscheme.topologicalKrullDim_eq_dimension
    (topologicalKrullDim_ne_top_of_isProperOver _ hq)).trans (congrArg (Nat.cast : ℕ → WithBot ℕ∞) hc)

theorem ample_cut (hp : IsProjectiveOver K X) {d : ℕ}
    (hd : topologicalKrullDim X = ((d+1 : ℕ) : WithBot ℕ∞))
    (L : X.Modules) [L.IsLineBundle] (ha : IsAmple L)
    (s : Γ(L,⊤)) (hs : s ≠ 0) :
    ∃ D : EffectiveCartierDivisor X, Nonempty (D.lineBundle ≅ L) ∧
      topologicalKrullDim D.idealSheaf.subscheme = d := by
  obtain ⟨D,_,⟨e⟩⟩ := exists_effectiveCartierDivisor_of_regular_section L s
    (isRegular_germ_of_ne_zero L s hs)
  refine ⟨D,⟨e⟩,divisor_dimension K hp hd D ?_⟩
  intro h
  obtain ⟨u⟩ := D.nonempty_lineBundle_iso_unit_of_eq_top h
  have h₁ := trivial_small K hp L ha (e.symm ≪≫ u)
  have h₂ : (0 : WithBot ℕ∞) < ((d+1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast Nat.succ_pos d
  exact h₂.not_ge (hd ▸ h₁)

end
end RationalCurves.Positivity
