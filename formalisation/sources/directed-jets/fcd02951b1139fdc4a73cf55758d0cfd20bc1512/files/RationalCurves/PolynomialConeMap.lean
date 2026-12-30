import RationalCurves.ThroughSeedOpen

/-! On the whole affine parameter line the tuple maps into the
twisted cone over the initial point. Its origin maps to the seed. -/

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
theorem cone_map :
    ∃ z : Line K ⟶ (Z d.equations).left,
      z ≫ Cone.inclusion d.equations =
        (vector (M d.e) A.c.baseAffine A.generator (Polynomial.C.comp α) Q).left ∧
      Extension.origin K ≫ z =
        (point A.c.baseAffine α ≫ seed d.equations) ≫ (puncture d.equations).ι := by
  have he := (Cone.equations d.equations A.c.baseAffine A.generator
    (Polynomial.C.comp α) Q A.frame).mpr (by
      rw [RingHom.comp_assoc,hα,RingHom.comp_id]
      exact hQ.2.2.2.1)
  obtain ⟨z,hz⟩ := (cone_points d.equations _).mp he
  refine ⟨z,hz,?_⟩
  apply (cancel_mono (Cone.inclusion d.equations)).mp
  rw [Category.assoc,Category.assoc,hz]
  change _ = (point A.c.baseAffine α ≫ seed d.equations) ≫ embed d.equations
  have h₀ : (Polynomial.constantCoeff (R := K)).comp (Polynomial.C.comp α) = α := by
    apply RingHom.ext
    intro x
    simp
  have hc : Polynomial.constantCoeff ∘ Q = α ∘ A.seedValues := by
    funext i
    exact hQ.1 i
  rw [Extension.origin,vector_change,A.seed_vector,h₀,hc]

end Data.Chart
end
end RationalCurves.Cone
