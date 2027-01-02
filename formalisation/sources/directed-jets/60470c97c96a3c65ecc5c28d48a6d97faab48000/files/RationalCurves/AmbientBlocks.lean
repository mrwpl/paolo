import RationalCurves.AmbientHomogeneity
import RationalCurves.JetWeightFrame

/-! Descent of the ambient homogeneous polynomials. Each component
of every Taylor block changes by the same line-frame ratio. -/

open AlgebraicGeometry CategoryTheory Opposite Module
open scoped Classical
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2400

variable {X : Scheme.{u}} {A B C : X.Opens} {J : Type v} {k r : ℕ} [NeZero k]

structure ScalarChanges (U : Charts X J) where
  factor : ∀ (i j : J) {A : X.Opens}, A ≤ U.domain i → A ≤ U.domain j → Γ(X,A)
  ident : ∀ i {A} (a : A ≤ U.domain i), factor i i a a = 1
  mul : ∀ i j l {A} (a : A ≤ U.domain i) (b : A ≤ U.domain j) (c : A ≤ U.domain l),
    factor i j a b * factor j l b c = factor i l a c
  compat : ∀ i j {A B} (a : A ≤ U.domain i) (b : A ≤ U.domain j) (h : B ≤ A),
    restriction h (factor i j a b) = factor i j (h.trans a) (h.trans b)

namespace ScalarChanges
variable {U : Charts X J} (L : ScalarChanges U) (k : ℕ) [NeZero k] (r m : ℕ)

def ambient : WeightCocycle U (Weights.jet k) r m where
  act i j _ a b := Jets.rescalePiece (L.factor i j a b) m
  ident i _ a p := by
    rw [L.ident]
    exact Subtype.ext (Jets.rescale_one p.val)
  mul i j l _ a b c p := by
    rw [← L.mul i j l a b c]
    exact Subtype.ext (Jets.rescale_comp _ _ p.val)
  restrict i j _ _ a b h p := by
    rw [← L.compat i j a b h]
    exact Subtype.ext (Jets.rescale_map _ _ p.val)

end ScalarChanges
end
end RationalCurves
