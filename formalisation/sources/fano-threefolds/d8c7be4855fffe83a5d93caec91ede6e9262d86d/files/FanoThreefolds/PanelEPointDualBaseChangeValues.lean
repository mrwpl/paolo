import FanoThreefolds.PanelEPointProjAtlasGlobalAlgebra

noncomputable section

open TensorProduct
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

private theorem extension_values_iff {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (e : S ⊗[R] M ≃ₗ[S] N) (f : Module.Dual R M) (J : Ideal S) :
    (∀ y, extendFunctional e f y ∈ J) ↔ ∀ x, algebraMap R S (f x) ∈ J := by
  constructor
  · intro h x
    simpa only [extendFunctional_one] using h (e (1 ⊗ₜ[R] x))
  · intro h y
    obtain ⟨z,rfl⟩ := e.surjective y
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simpa only [map_add] using J.add_mem ha hb
    | tmul c w =>
      rw [tmul_eq_smul_one_tmul c, map_smul, map_smul, extendFunctional_one, smul_eq_mul]
      exact J.mul_mem_left c (h w)

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

theorem onDual_values_ideal_iff {A B : Type*} [CommRing A] [CommRing B]
    [pa : Algebra k A] [pb : Algebra K B] (e : CoefficientChange.RingComparison pa pb)
    (l : CoefficientChange.DualThree k A) (J : Ideal B) :
    (∀ v, CoefficientChange.onDual e l v ∈ J) ↔
      ∀ w, CoefficientChange.ringMap e (l w) ∈ J := by
  letI : Algebra A B := (CoefficientChange.ringMap e).toAlgebra
  unfold CoefficientChange.onDual
  exact extension_values_iff _ l J

end FanoThreefolds.PanelE.PointProjAtlas
