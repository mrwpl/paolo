import StacksFrontier.RingTheory.GradedAlgebra.GenusOneSectionRing

namespace DelPezzo.WeightedSextic

/-- The actual restriction of a graded surface algebra to its degree-one genus-one
member. The conditions express exactness of restriction in every degree and regularity
of its degree-one kernel generator. -/
structure HyperplaneRestriction {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (ℬ : ℕ → Submodule k B) [GradedAlgebra ℬ] where
  φ : A →ₐ[k] B
  r : A
  r_mem : r ∈ 𝒜 1
  map_r : φ r = 0
  graded : ∀ n a, a ∈ 𝒜 n → φ a ∈ ℬ n
  onto : ∀ n b, b ∈ ℬ n → ∃ a ∈ 𝒜 n, φ a = b
  injective_mul : ∀ n (a : A), a ∈ 𝒜 n → r * a = 0 → a = 0
  kernel_zero : ∀ a ∈ 𝒜 0, φ a = 0 → a = 0
  divisible : ∀ n a, a ∈ 𝒜 (n + 1) → φ a = 0 → ∃ b ∈ 𝒜 n, a = r * b

end DelPezzo.WeightedSextic
