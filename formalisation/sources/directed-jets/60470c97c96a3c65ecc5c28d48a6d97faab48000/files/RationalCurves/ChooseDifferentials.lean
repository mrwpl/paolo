import RationalCurves.DifferentialMinors
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Kaehler.Basic

/-! Find a pair of minors nonzero at any specified point, before shrinking.
The residue map need not be onto. The basis and the restriction to the
distribution are expressed in the actual section modules. -/

open Module KaehlerDifferential
open scoped KaehlerDifferential
universe u v w
namespace RationalCurves.EtaleChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A : Type u} [CommRing A] {K : Type v} [Field K] {n r : ℕ}

def scalar (φ : A →+* K) (n : ℕ) : (Fin n → A) →ₛₗ[φ] (Fin n → K) where
  toFun v := φ ∘ v
  map_add' x y := by ext; simp
  map_smul' c v := by ext; simp

theorem scalar_basis (φ : A →+* K) (i : Fin n) :
    scalar φ n (Pi.basisFun A _ i) = Pi.basisFun K _ i := by
  ext j
  simp [scalar, Pi.single_apply, apply_ite φ]

theorem scalar_span (φ : A →+* K) {J : Type w} (v : J → Fin n → A)
    (h : Submodule.span A (Set.range v) = ⊤) :
    Submodule.span K (Set.range (scalar φ n ∘ v)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun K (Fin n)).span_eq,Set.range_comp]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← scalar_basis φ i]
  exact Submodule.image_span_subset_span (scalar φ n) _
    ⟨Pi.basisFun A _ i,by rw [h]; trivial,rfl⟩

theorem restrict_map (φ : A →+* K)
    (p : (Fin n → A) →ₗ[A] (Fin r → A)) (hp : Function.Surjective p) :
    ∃ f : (Fin n → K) →ₗ[K] (Fin r → K), Function.Surjective f ∧
      ∀ x, f (scalar φ n x) = scalar φ r (p x) := by
  let f := ((LinearMap.toMatrix' p).map φ).mulVecLin
  have e (x) : f (scalar φ n x) = scalar φ r (p x) := by
    ext i
    change _ = φ (p x i)
    rw [← LinearMap.toMatrix'_mulVec p x, RingHom.map_mulVec]
    rfl
  refine ⟨f,LinearMap.range_eq_top.mp (top_unique ?_),e⟩
  rw [← (Pi.basisFun K (Fin r)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,hx⟩ := hp (Pi.basisFun A _ i)
  exact ⟨_,(e x).trans (by rw [hx,scalar_basis])⟩

theorem choose_at (φ : A →+* K) {J : Type w} (v : J → Fin n → A)
    (h : Submodule.span A (Set.range v) = ⊤)
    (p : (Fin n → A) →ₗ[A] (Fin r → A)) (hp : Function.Surjective p) :
    ∃ t : Fin n ↪ J, ∃ a : Fin r ↪ Fin n,
      φ (Matrix.of (fun i => v (t i))).det ≠ 0 ∧
      φ (Matrix.of (fun i => p (v (t (a i))))).det ≠ 0 := by
  obtain ⟨f,hf,e⟩ := restrict_map φ p hp
  obtain ⟨t,a,h₁,h₂⟩ := select _ (scalar_span φ v h) f hf
  refine ⟨t,a,?_,?_⟩
  · rw [RingHom.map_det]
    exact h₁
  · rw [RingHom.map_det]
    simp only [Function.comp_apply,e] at h₂
    exact h₂

end
end RationalCurves.EtaleChart
