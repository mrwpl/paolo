import FanoThreefolds.PanelEPointDualBaseChangeValues

noncomputable section

open TensorProduct
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v a b i j

/-- If the whole section space extends by scalars, an upper ideal contains
every upper evaluation exactly when it contains every extended lower evaluation. -/
theorem complete_values_ideal_iff {k : Type u} {K : Type v} {A : Type a} {B : Type b}
    {V : Type i} {W : Type j}
    [Field k] [Field K] [Algebra k K] [CommRing A] [CommRing B]
    [pa : Algebra k A] [pb : Algebra K B]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module K W]
    (e : CoefficientChange.RingComparison pa pb)
    (lo : V →ₗ[k] CoefficientChange.DualThree k A)
    (hi : W →ₗ[K] CoefficientChange.DualThree K B) (E : K ⊗[k] V ≃ₗ[K] W)
    (one : ∀ x : V, hi (E (1 ⊗ₜ[k] x)) = CoefficientChange.onDual e (lo x)) (J : Ideal B) :
    (∀ y w, hi y w ∈ J) ↔ ∀ x v, CoefficientChange.ringMap e (lo x v) ∈ J := by
  constructor
  · intro upper x
    apply (onDual_values_ideal_iff e (lo x) J).1
    rw [← one x]
    exact upper _
  · intro lower y w
    obtain ⟨z, rfl⟩ := E.surjective y
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simpa only [map_add, LinearMap.add_apply] using J.add_mem ha hb
    | tmul c x =>
      rw [tmul_eq_smul_one_tmul c, E.map_smul, hi.map_smul, LinearMap.smul_apply, one,
        Algebra.smul_def]
      exact J.mul_mem_left _ ((onDual_values_ideal_iff e (lo x) J).2 (lower x) w)

end FanoThreefolds.PanelE.PointProjAtlas
