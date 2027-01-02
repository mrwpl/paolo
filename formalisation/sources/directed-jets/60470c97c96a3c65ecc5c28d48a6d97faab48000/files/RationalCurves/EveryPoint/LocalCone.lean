import RationalCurves.EveryPoint.LocalParameter
import RationalCurves.EveryPoint.FieldSolution
import RationalCurves.ImageChartRing

/-! Evaluate the polynomial at the local coordinate of the generic
mark. Its image lies on the twisted cone and reduces to the diagonal
under the residue homomorphism. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
set_option maxRecDepth 4500

open AffinePoint EveryPoint
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r b : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)
    {F R : Type u} [Field F] [CommRing R]
    (α : Γ(X,A.c.base) →+* F) (Q : Fin (d.N+1) → Polynomial F)
    (hQ : A.ExtendedSolution (α.comp (fieldOn K A.c.base)) α b Q)
    (s : R →+* F) (k : F →+* R) (t : R) (hk : s.comp k = RingHom.id _) (ht : s t = 0)
open Polynomial

include hQ hk ht in
theorem local_cone :
    ∃ z : space R ⟶ (Z d.equations).left,
      z ≫ Cone.inclusion d.equations =
        (vector (M d.e) A.c.baseAffine A.generator (k.comp α) (eval₂RingHom k t ∘ Q)).left ∧
      Spec.map (CommRingCat.ofHom s) ≫ z =
        (point A.c.baseAffine α ≫ seed d.equations) ≫ (puncture d.equations).ι := by
  have he := (Cone.equations d.equations A.c.baseAffine A.generator
    (k.comp α) (eval₂RingHom k t ∘ Q) A.frame).mpr (by
      intro a
      have e := congrArg (eval₂RingHom k t) (hQ.2.2.2.1 a)
      rw [MvPolynomial.map_eval₂Hom,← RingHom.comp_assoc,eval₂RingHom_comp_C,map_zero] at e
      rw [RingHom.comp_assoc]
      exact e)
  obtain ⟨z,hz⟩ := (cone_points d.equations _).mp he
  refine ⟨z,hz,?_⟩
  apply (cancel_mono (Cone.inclusion d.equations)).mp
  rw [Category.assoc,Category.assoc,hz]
  change _ = (point A.c.baseAffine α ≫ seed d.equations) ≫ embed d.equations
  have hc : s ∘ (eval₂RingHom k t ∘ Q) = α ∘ A.seedValues := by
    funext j
    change s.comp (eval₂RingHom k t) (Q j) = _
    rw [evaluates_at_mark s k t hk ht]
    exact hQ.1 j
  rw [vector_change,A.seed_vector,← RingHom.comp_assoc,hk,RingHom.id_comp,hc]

end Data.Chart
end
end RationalCurves.Cone
