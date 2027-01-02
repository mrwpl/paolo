import RationalCurves.SectionIncrements

/-! Serre vanishing on the kernel makes both germs additive. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open scoped AlgebraicGeometry
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]

open Filter
variable [IsNoetherian X] (hp : IsProjectiveOver K X) (T H : X.Modules) [T.IsLineBundle] [H.IsLineBundle]
    (ht : IsAmple T) {S : ShortComplex X.Modules} [S.X₁.IsCoherent] [S.X₂.IsCoherent]
    (hS : S.ShortExact)

include hp hS ht in
theorem sizes_add : sizes K T S.X₂ = sizes K T S.X₁ + sizes K T S.X₃ := by
  have := ((isProjectiveOver_iff_isProper_and_isAmple K X).mp hp).1
  obtain ⟨N,hN⟩ := sheafCohomology_tensor_pow_subsingleton_of_isAmple_of_isProper_over_noetherianRing
    (X ↘ Spec (CommRingCat.of K)) T ht S.X₁
  apply Germ.coe_eq.mpr
  exact eventually_atTop.mpr ⟨N,fun n hn => count_tensor_add K hp (tensorPow T n) hS (hN n hn)⟩

include hp hS ht in
theorem sizes_tensor_add :
    sizes K T (Scheme.Modules.tensor S.X₂ H) =
      sizes K T (Scheme.Modules.tensor S.X₁ H) + sizes K T (Scheme.Modules.tensor S.X₃ H) := by
  have : (MonoidalCategory.tensorRight H).IsEquivalence :=
    isEquivalence_tensorRight_of_isLineBundle H
  have : PreservesColimitsOfShape (Discrete PEmpty.{1}) (MonoidalCategory.tensorRight H) :=
    inferInstance
  have : (MonoidalCategory.tensorRight H).PreservesZeroMorphisms := inferInstance
  have he := hS.map_of_exact (MonoidalCategory.tensorRight H)
  have h₁ : (S.map (MonoidalCategory.tensorRight H)).X₁.IsCoherent := coherent_right H S.X₁
  have h₂ : (S.map (MonoidalCategory.tensorRight H)).X₂.IsCoherent := coherent_right H S.X₂
  rw [sizes_iso K T (tensorIsoTensorObj S.X₁ H),sizes_iso K T (tensorIsoTensorObj S.X₂ H),
    sizes_iso K T (tensorIsoTensorObj S.X₃ H)]
  have eq := sizes_add K hp T ht he
  exact eq

include hp hS ht in
theorem cost_add :
    cost K T H S.X₂ = cost K T H S.X₁ + cost K T H S.X₃ := by
  unfold cost
  rw [sizes_add K hp T ht hS,sizes_tensor_add K hp T _ ht hS]
  abel

end
end RationalCurves.Positivity
