import RationalCurves.ConePoints
import RationalCurves.SeedChartTest

/-! Coordinate calculation on a seed chart. The ambient vector is read
by evaluating the actual tautological sections. Reduction at zero gives
the distinguished section, as a morphism. -/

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

abbrev seedValues := P.c.σ ∘ P.w

variable {R : Type u} [CommRing R] (α : Γ(X,P.c.base) →+* R)

theorem to_vector (f : Γ(punctured d.equations,P.c.domain) →+* R)
    (hf : point P.c.affine f ≫ π₁ d.equations = point P.c.baseAffine α) :
    point P.c.affine f ≫ embed d.equations =
      (vector (M d.e) P.c.baseAffine P.generator α (f ∘ P.w)).left := by
  have h₁ := (congrArg (point P.c.affine f ≫ ·) (parameter_left d.equations)).trans hf
  refine vector_pull (M d.e) P.c.baseAffine P.generator α (f ∘ P.w)
    (point P.c.affine f) h₁ (puncturedConeToProduct.toTot d.e d.equations (M d.e)
      d.equations.deg_pos) P.fst (lands _ _) P.w (fun j => ?_) (fun j => ?_)
  · have t := P.trivialize.coord_smul_frame le_rfl
      ((fibreLine d.equations).res le_top (tupleSection d.equations j))
    rw [res_self] at t
    exact t.symm
  · exact (toGlobal_point P.c.affine f _).symm

theorem seed_vector :
    (point P.c.baseAffine α ≫ seed d.equations) ≫ embed d.equations =
      (vector (M d.e) P.c.baseAffine P.generator α (α ∘ P.seedValues)).left := by
  have he : (point P.c.baseAffine α ≫ seed d.equations) ≫ π₁ d.equations =
      point P.c.baseAffine α := by rw [Category.assoc,seed_left,Category.comp_id]
  rw [along _ _ P.c.affine P.c.section_mem] at he ⊢
  exact P.to_vector α _ he

theorem at_origin {k : ℕ} (x : Fin (d.N+1) → Trunc R (k+1))
    (hx : ∀ j, atZero k (x j) = α (P.seedValues j)) :
    Jets.closed k ≫
      (vector (M d.e) P.c.baseAffine P.generator ((constants k).comp α) x).left =
      (point P.c.baseAffine α ≫ seed d.equations) ≫ embed d.equations := by
  have he : (atZero k).comp ((constants k).comp α) = α := by
    ext z
    change atZero k (reduce (k+1) (Polynomial.C (α z))) = _
    rw [atZero_reduce,Polynomial.coeff_C_zero]
  have hx' : atZero k ∘ x = α ∘ P.seedValues := funext hx
  rw [Jets.closed,vector_change,he,hx',seed_vector]

end Data.Chart
end Cone
end
end RationalCurves
