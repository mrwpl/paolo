import RationalCurves.FibreValueRestriction
import RationalCurves.RelativeEvaluation
import MiyaokaMori.AlgebraicGeometry.Proj.Twist.Stacks01mw

/-! On an affine base chart, reduction of the relative section at
a point is detected by the homogeneous prime of the corresponding
point of the affine-base Proj. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory TensorProduct
universe u
namespace RationalCurves.Value
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800

open Scheme.relativeProj
variable {X : Scheme.{u}} (S : X.GradedQCAlgebra) (m : ℕ) (U : X.affineOpens)
    (a : Γ(S.part m,U.1)) (y : (Scheme.relativeProj S).left)
    (hy : y ∈ (Scheme.relativeProj S).hom ⁻¹ᵁ U.1)

theorem zeroAt_eval :
    zeroAt (evaluationLocal S m U a) y hy ↔
    IsZeroAt (Proj.twistSection (S.sectionsGrading U.1)
      (S.sectionsOf U.1 m a).1 (S.sectionsOf U.1 m a).2)
      ((affineIso S U).hom ⟨y,hy⟩) := by
  let V := (Scheme.relativeProj S).hom ⁻¹ᵁ U.1
  let φ := (affineIso S U).hom
  let G := Proj.twist (S.sectionsGrading U.1) (m : ℤ)
  let T := twist S (m : ℤ)
  let p : V := ⟨y,hy⟩
  let W := φ ⁻¹ᵁ ⊤
  let e := (twistAffineIso S U (m : ℤ)).symm
  let s : Γ(G,⊤) := Proj.twistSection (S.sectionsGrading U.1)
    (S.sectionsOf U.1 m a).1 (S.sectionsOf U.1 m a).2
  let t : Γ((Scheme.Modules.pullback φ).obj G,W) :=
    ((pullbackPushforwardAdjunction φ).unit.app G).app ⊤ s
  let v : Γ(T,V.ι ''ᵁ W) := e.hom.app W t
  have hx : p ∈ W := trivial
  exact (zeroAt_res v (evaluationLocal_le S U) y hy).trans
    ((zeroAt_open V.ι T W v p hx).symm.trans
      ((zeroAt_iso e t p hx).trans (zeroAt_unit φ s p trivial)))

include hy in
theorem section_at_prime
    (h : ∃ z ∈ S.sectionsGrading U.1 m,
      (affineIso S U).hom ⟨y,hy⟩ ∈ Proj.basicOpen (S.sectionsGrading U.1) z) :
    ¬zeroAt (M := twist S (m : ℤ)) (U := (Scheme.relativeProj S).hom ⁻¹ᵁ U.1)
      ((ProjectiveSections.compare S m).app U.1 a :
      Γ(twist S (m : ℤ),(Scheme.relativeProj S).hom ⁻¹ᵁ U.1)) y hy ↔
    S.ofPiece U.1 m a ∉ ((affineIso S U).hom ⟨y,hy⟩).asHomogeneousIdeal := by
  rw [ProjectiveSections.compare_eval S m U,zeroAt_eval]
  exact Proj.not_isZeroAt_twistSection_iff_of_exists_mem_basicOpen _ _ _ _ h

end
end RationalCurves.Value
