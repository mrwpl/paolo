import RationalCurves.PolynomialConeMap

/-! Read the coordinates on the actual regular chart. The first
projection stays fixed, the second will be the desired map. -/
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
    (α : Γ(X,A.c.base) →+* K)
    (Q : Fin (d.N+1) → Polynomial K)

variable {b : ℕ} (hα : α.comp (fieldOn K A.c.base) = RingHom.id K)
    (hQ : A.Solution α b Q)

include hα hQ in
theorem polynomial_lift :
    ∃ p : Polynomial K, p ≠ 0 ∧
      ∃ o : space K ⟶ patch p, o ≫ onLine p = Extension.origin K ∧
      ∃ β : Γ(punctured d.equations,A.c.domain) →+* Localization.Away p,
        point A.c.affine β ≫ π₁ d.equations = point A.c.baseAffine ((scalars p).comp α) ∧
        o ≫ point A.c.affine β = point A.c.baseAffine α ≫ seed d.equations ∧
        β ∘ A.w = algebraMap (Polynomial K) (Localization.Away p) ∘ Q := by
  obtain ⟨z,hz,h₀⟩ := A.cone_map α Q hα hQ
  obtain ⟨p,hp,o,ho,h,hw,he⟩ := A.neighbourhood α z h₀
  let β := read h hw
  have e : point A.c.affine β = h := point_read A.c.affine h hw
  have h₁ : point A.c.affine β ≫ embed d.equations =
      (vector (M d.e) A.c.baseAffine A.generator ((scalars p).comp α)
        (algebraMap (Polynomial K) (Localization.Away p) ∘ Q)).left := by
    rw [e,embed,← Category.assoc,he,Category.assoc,hz,onLine,vector_change]
    rfl
  have ha : point A.c.affine β ≫ π₁ d.equations =
      point A.c.baseAffine ((scalars p).comp α) := by
    refine (congrArg (point A.c.affine β ≫ ·) (embed_over d.equations)).symm.trans ?_
    rw [← Category.assoc,h₁,vector_over]
  refine ⟨p,hp,o,ho,β,ha,?_,?_⟩
  · apply (cancel_mono (puncture d.equations).ι).mp
    rw [e,Category.assoc,he,← Category.assoc,ho,h₀]
  · apply vector_inj (M d.e) A.c.baseAffine _ ((scalars p).comp α) A.frame
    exact (A.to_vector _ β ha).symm.trans h₁

end Data.Chart
end
end RationalCurves.Cone
