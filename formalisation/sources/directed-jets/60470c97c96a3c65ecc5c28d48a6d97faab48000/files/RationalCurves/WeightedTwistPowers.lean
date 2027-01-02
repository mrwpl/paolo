import RationalCurves.AmbientPolarization
import MiyaokaMori.AlgebraicGeometry.Proj.Twist.TwistPowerIso

/-! Powers of the factorial twist. Adapted from MiyaokaMori
(19bb10861c147ef393d002cdb03489130b653880), AlgebraicGeometry/
Proj/Twist/TwistPowerIso.lean, Apache-2.0. Use the weighted coordinate
cover to check multiplication. No degree-one generation of a Veronese
is needed for this version. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.WeightedAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3700

variable {X : Scheme.{u}} {S : X.GradedQCAlgebra} {σ : Type u} {w : σ → ℕ}
  (Q : S.toGradedAffineAlgebra.WeightedPolynomialAtlas w)
  (d : ℕ) (hd : ∀ j, w j ∣ d) (h : 0 < d)

include hd h in
theorem mul_chart (i : Q.I) (a b : ℤ) (ha : (d : ℤ) ∣ a) :
    IsIso (Proj.twistMul (S.sectionsGrading (affine Q i).1) a b) := by
  apply moduleHom_isIso_of_locally_isIso
  intro x
  obtain ⟨z,hz,hx⟩ := exists_same_degree Q i d hd x
  refine ⟨_,hx,?_⟩
  obtain ⟨t,rfl⟩ := ha
  have e := (Proj.twist_mul_isIso_on_basicOpen
    (S.toGradedAffineAlgebra.grading (Q.chart i)) z hz h t b).2
  rw [mul_comm t (d : ℤ)] at e
  exact e

open Scheme.relativeProj

include Q hd h in
theorem mul (a b : ℤ) (ha : (d : ℤ) ∣ a) :
    IsIso (twistMul S a b) := by
  apply moduleHom_isIso_of_locally_isIso
  intro x
  obtain ⟨i,hi⟩ := Q.covers ((Scheme.relativeProj S).hom x)
  let U := affine Q i
  refine ⟨(Scheme.relativeProj S).hom ⁻¹ᵁ U.1, hi, ?_⟩
  haveI := mul_chart Q d hd h i a b ha
  have e := twistMulLocal_isIso S a b U
  unfold Scheme.relativeProj.twistMul
  dsimp only
  rw [restrictFunctor_map_glueHom
    (fun V : X.affineOpens => (Scheme.relativeProj S).hom ⁻¹ᵁ V.1) _ _ _
    (twistMulLocal S a b) _ U]
  exact e

include Q hd h in
theorem pow (ℓ : ℕ) : IsIso (twistPowHom S d ℓ) := by
  induction ℓ with
  | zero =>
    rw [twistPowHom_zero]
    exact twistPowHomZero_isIso S d
  | succ ℓ ih =>
    rw [twistPowHom_succ]
    haveI := mul Q d hd h ((ℓ*d : ℕ) : ℤ) d ⟨ℓ, by push_cast; ring⟩
    exact twistPowHomStep_isIso S d ℓ _

end
end RationalCurves.WeightedAtlas

namespace RationalCurves.Ambient
noncomputable section

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

def powers (ℓ : ℕ) : tensorPow (twist L k r k.factorial) ℓ ≅
    twist L k r (ℓ*k.factorial) := by
  haveI : IsIso (Scheme.relativeProj.twistPowHom (algebra L k r) k.factorial ℓ) :=
    WeightedAtlas.pow (S := algebra L k r) (atlas L k r) k.factorial (divides k r) (Nat.factorial_pos k) ℓ
  let e := asIso (Scheme.relativeProj.twistPowHom (algebra L k r) k.factorial ℓ)
  exact e

end
end RationalCurves.Ambient
