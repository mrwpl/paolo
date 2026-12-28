import RationalCurves.ProjectiveCoordinates
import MiyaokaMori.AlgebraicGeometry.Proj.Twist.Stacks01o4

/-! Invertibility of twists on a weighted affine atlas. A multiple
of every weight suffices for the chartwise frames. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace RationalCurves.WeightedAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} {S : X.GradedAffineAlgebra} {σ : Type u} {w : σ → ℕ}
  (P : S.WeightedPolynomialAtlas w) (hw : ∀ i, 0 < w i) (i : P.I)

open Scheme.Modules

theorem tw_line (d : ℕ) (hd : ∀ j, w j ∣ d) (h : 0 < d) :
    (Proj.twist (S.grading (P.chart i)) d).IsLineBundle := by
  apply IsLineBundle.of_restrict_nhds
  intro x
  obtain ⟨f,hf,hx⟩ := exists_same_degree P i d hd x
  refine ⟨_,hx,?_⟩
  obtain ⟨e⟩ := (Proj.twist_mul_isIso_on_basicOpen (S.grading (P.chart i)) f hf h 1 0).1
  rw [one_mul] at e
  exact IsLineBundle.of_iso e.symm

variable {T : X.GradedQCAlgebra} (Q : T.toGradedAffineAlgebra.WeightedPolynomialAtlas w)

def affine (j : Q.I) : X.affineOpens := ⟨(Q.chart j).toOpens,(Q.chart j).2⟩

include Q in
theorem twist_line (d : ℕ) (hd : ∀ j, w j ∣ d) (h : 0 < d) :
    (Scheme.relativeProj.twist T d).IsLineBundle := by
  apply IsLineBundle.of_restrict_nhds
  intro x
  obtain ⟨j,hj⟩ := Q.covers ((Scheme.relativeProj T).hom x)
  exact ⟨(Scheme.relativeProj T).hom ⁻¹ᵁ (affine Q j).1,hj,Scheme.relativeProj.twist_restrict_isLineBundle_of_affine T d
    (affine Q j) (tw_line Q j d hd h)⟩

end
end RationalCurves.WeightedAtlas
