import MiyaokaMori.AlgebraicGeometry.Divisors.RationalSections.RationalSectionDivisor
import MiyaokaMori.AlgebraicGeometry.Divisors.RationalSections.RationalSectionOrdGenerator
import MiyaokaMori.AlgebraicGeometry.Modules.Stalk.StalkTensorPairing
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.ModulesTensor
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ModulesPullbackMonoidal

/-! Adapted from the tensor-product step in MiyaokaMori,
19bb10861c147ef393d002cdb03489130b653880, AlgebraicGeometry/Chow/
ChernClass/RationalSectionDivisorTensor.lean (Apache-2.0). Use only
the stalk generator and order argument for divisors of sections. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem generator_ne_zero {W : Scheme.{u}} [IsIntegral W]
    (M : W.Modules) [M.IsLineBundle] (z : W) (t : M.presheaf.stalk z)
    (ht : Submodule.span (W.presheaf.stalk z) {t} = ⊤) :
    moduleStalkToGenericFiber W M z t ≠ 0 := by
  obtain ⟨s₀, hs₀⟩ := Scheme.Modules.exists_stalk_genericPoint_ne_zero M
  obtain ⟨g, hg⟩ := Scheme.Modules.exists_smul_toGenericFiber_eq M z t ht s₀
  intro h0
  apply hs₀
  rw [← hg, h0]
  exact smul_zero (A := M.presheaf.stalk (genericPoint W)) g

/-- (T1) **Stacks 02SL**: the divisor of rational sections is additive under tensor products. -/
theorem product_divisor {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] (A B : W.Modules) [A.IsLineBundle] [B.IsLineBundle]
    [(Scheme.Modules.tensor A B).IsLineBundle]
    (s : A.stalk (genericPoint W)) (t : B.stalk (genericPoint W)) (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ u : (Scheme.Modules.tensor A B).stalk (genericPoint W), u ≠ 0 ∧
      (Scheme.Modules.tensor A B).rationalSectionDivisor u =
        A.rationalSectionDivisor s + B.rationalSectionDivisor t := by
  obtain ⟨μ, hsmul, hgen, hspan⟩ := Scheme.Modules.exists_stalkTensorPairing A B
  have key : ∀ z : W, ∃ (f g : W.functionField) (τ : (Scheme.Modules.tensor A B).presheaf.stalk z),
      f ≠ 0 ∧ g ≠ 0 ∧ Submodule.span (W.presheaf.stalk z) {τ} = ⊤ ∧
      (f * g) • moduleStalkToGenericFiber W (Scheme.Modules.tensor A B) z τ
        = μ (genericPoint W) s t ∧
      A.rationalSectionOrd s z = W.ord f z ∧ B.rationalSectionOrd t z = W.ord g z := by
    intro z
    obtain ⟨a, ha⟩ := Scheme.Modules.exists_stalk_generator A z
    obtain ⟨b, hb⟩ := Scheme.Modules.exists_stalk_generator B z
    obtain ⟨f, hf⟩ := Scheme.Modules.exists_smul_toGenericFiber_eq A z a ha s
    obtain ⟨g, hg⟩ := Scheme.Modules.exists_smul_toGenericFiber_eq B z b hb t
    have hf0 : f ≠ 0 := by
      intro h0; apply hs; rw [← hf, h0]; exact zero_smul _ _
    have hg0 : g ≠ 0 := by
      intro h0; apply ht; rw [← hg, h0]; exact zero_smul _ _
    refine ⟨f, g, μ z a b, hf0, hg0, hspan z a b ha hb, ?_,
      Scheme.Modules.rationalSectionOrd_eq_ord_of_generator A z a ha f s hs hf,
      Scheme.Modules.rationalSectionOrd_eq_ord_of_generator B z b hb g t ht hg⟩
    rw [← hgen z a b, ← hsmul, hf, hg]
  obtain ⟨f₀, g₀, τ₀, hf₀, hg₀, hτ₀, hu₀, -, -⟩ := key (genericPoint W)
  have hu : μ (genericPoint W) s t ≠ 0 := by
    rw [← hu₀]
    exact smul_ne_zero (mul_ne_zero hf₀ hg₀)
      (generator_ne_zero _ _ τ₀ hτ₀)
  refine ⟨μ (genericPoint W) s t, hu, ?_⟩
  ext z
  obtain ⟨f, g, τ, hf, hg, hτ, huz, hordA, hordB⟩ := key z
  show (Scheme.Modules.tensor A B).rationalSectionOrd _ z =
    A.rationalSectionOrd s z + B.rationalSectionOrd t z
  rw [Scheme.Modules.rationalSectionOrd_eq_ord_of_generator _ z τ hτ (f * g) _ hu huz,
    Scheme.ord_mul hf hg, hordA, hordB]

end
end RationalCurves.CurveDegree
