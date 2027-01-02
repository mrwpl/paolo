import RationalCurves.PolynomialChartLift
import RationalCurves.ExtendParameter

/-! Parameters for the actual projective morphism. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open AffinePoint Extension
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

structure Parametrization where
  b : ℕ
  α : Γ(X,A.c.base) →+* K
  field : α.comp (fieldOn K A.c.base) = RingHom.id K
  Q : Fin (d.N+1) → Polynomial K
  sol : A.Solution α b Q
  p : Polynomial K
  np : p ≠ 0
  o : space K ⟶ patch p
  origin_eq : o ≫ onLine p = Extension.origin K
  β : Γ(punctured d.equations,A.c.domain) →+* Localization.Away p
  first : point A.c.affine β ≫ π₁ d.equations = point A.c.baseAffine ((scalars p).comp α)
  initial : o ≫ point A.c.affine β = point A.c.baseAffine α ≫ seed d.equations
  entries : β ∘ A.w = algebraMap (Polynomial K) (Localization.Away p) ∘ Q
  φ : ProjectiveLine K ⟶ X
  realizes : Extension.inclusion p ≫ φ = point A.c.affine β ≫ π₂ d.equations
  base_eq : φ ≫ overField K X = ProjectiveLine K ↘ Spec (CommRingCat.of K)

theorem parameter_over (α : Γ(X,A.c.base) →+* K)
    (hα : α.comp (fieldOn K A.c.base) = RingHom.id K)
    (p : Polynomial K) (β : Γ(punctured d.equations,A.c.domain) →+* Localization.Away p)
    (first : point A.c.affine β ≫ π₁ d.equations = point A.c.baseAffine ((scalars p).comp α)) :
    (point A.c.affine β ≫ π₂ d.equations) ≫ overField K X =
      Spec.map (CommRingCat.ofHom (scalars p)) := by
  have he : π₁ d.equations ≫ overField K X = π₂ d.equations ≫ overField K X := by
    rw [π₁,π₂,Category.assoc,Category.assoc,Limits.pullback.condition]
  rw [Category.assoc,← he,← Category.assoc,first,← change_ring,Category.assoc,
    Specialize.above_field _ _ hα,Category.comp_id]

end Data.Chart
end
end RationalCurves.Cone
