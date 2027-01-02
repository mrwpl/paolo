import RationalCurves.PointAtSeed

/-! Ambient tuples through the distinguished section satisfying the
scheme equations lift uniquely, on an arbitrary test algebra. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

namespace Data.Chart
variable {d} (P : d.Chart n r)

open AffinePoint Jets
variable {R : Type u} [CommRing R] (α : Γ(X,P.c.base) →+* R) {k : ℕ}

def coneEquations (x : Fin (d.N+1) → Trunc R (k+1)) : Prop :=
  ∀ j, MvPolynomial.eval₂Hom (((constants k).comp α).comp (fieldOn K P.c.base)) x
    (d.equations.F j) = 0

theorem through_seed (x : Fin (d.N+1) → Trunc R (k+1))
    (hx : ∀ j, atZero k (x j) = α (P.seedValues j)) :
    P.coneEquations α x ↔
      ∃! f : Γ(punctured d.equations,P.c.domain) →+* Trunc R (k+1),
        P.c.BasedArc α f ∧ f ∘ P.w = x := by
  let v := vector (M d.e) P.c.baseAffine P.generator ((constants k).comp α) x
  have he : P.coneEquations α x ↔
      ∃ g : space (Trunc R (k+1)) ⟶ punctured d.equations,
        g ≫ embed d.equations = v.left ∧
        Jets.closed k ≫ g = point P.c.baseAffine α ≫ seed d.equations :=
    (Cone.equations d.equations P.c.baseAffine _ _ x P.frame).symm.trans
      (puncture_lift d.equations v.left _ (P.at_origin α x hx))
  rw [he]
  constructor
  · rintro ⟨g,hg,h₀⟩
    have hp : g ≫ π₁ d.equations = point P.c.baseAffine ((constants k).comp α) := by
      refine (congrArg (g ≫ ·) (embed_over d.equations)).symm.trans ?_
      rw [← Category.assoc,hg]
      exact vector_over _ _ _ _ _
    obtain ⟨f,⟨hf,ef⟩,_⟩ := P.c.arc_lift α g hp h₀
    refine ⟨f,⟨hf,?_⟩,?_⟩
    · apply vector_inj (M d.e) P.c.baseAffine _ ((constants k).comp α) P.frame
      dsimp only
      rw [← P.to_vector _ f ((P.c.pointed α f).mp hf).1,ef,hg]
    · intro f' hf'
      apply point_inj P.c.affine
      apply (cancel_mono (embed d.equations)).mp
      rw [ef,hg,P.to_vector _ f' ((P.c.pointed α f').mp hf'.1).1,hf'.2]
  · rintro ⟨f,⟨hf,ef⟩,_⟩
    obtain ⟨a,b⟩ := (P.c.pointed α f).mp hf
    refine ⟨point P.c.affine f,?_,b⟩
    rw [P.to_vector _ f a,ef]

end Data.Chart
end Cone
end
end RationalCurves
