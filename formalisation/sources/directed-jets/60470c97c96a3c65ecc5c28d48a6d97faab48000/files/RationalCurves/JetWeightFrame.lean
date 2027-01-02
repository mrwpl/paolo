import RationalCurves.JetWeightSheaf

/-! Rank and determinant transition of the descended sheaf. -/

open AlgebraicGeometry CategoryTheory Opposite Module
open scoped Classical
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2400

variable {X : Scheme.{u}} {A B C : X.Opens} {J : Type v} {k r : ℕ} [NeZero k]

open AlgebraicGeometry.Scheme.Modules
variable [NeZero r]
namespace WeightCocycle
variable {W : Weights k} {m : ℕ} {U : Charts X J} (D : WeightCocycle U W r m)

def frame (i : J) : BundleFrame D.sheaf (U.domain i) (Fin (W.count r m)) where
  basis V h := (W.monomialFrame m Γ(X,V) r).map (D.realize i h)
  compat a h z := by
    rw [Basis.map_apply,Basis.map_apply,D.realize_res,W.restrictMonomialFrame]

theorem rank : BundleRank D.sheaf (W.count r m) := by
  intro x
  obtain ⟨i,h⟩ := U.covers x
  exact ⟨_,h,⟨D.frame i⟩⟩

variable (i j : J) (a : A ≤ U.domain i) (b : A ≤ U.domain j)

theorem matrix_change :
    ((D.frame i).basis A a).toMatrix ((D.frame j).basis A b) =
      LinearMap.toMatrix (W.monomialFrame m Γ(X,A) r)
        (W.monomialFrame m Γ(X,A) r) (D.act i j a b) := by
  ext z t
  rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  change (W.monomialFrame m Γ(X,A) r).repr ((D.realize i a).symm
    (D.realize j b (W.monomialFrame m Γ(X,A) r t))) z = _
  rw [← D.realize_change i j a b, LinearEquiv.symm_apply_apply]

theorem det_change
    (s : Γ(moduleExteriorPower X D.sheaf (W.count r m),A)) :
    (D.frame i).detChart.coord _ a s = LinearMap.det (D.act i j a b) *
      (D.frame j).detChart.coord _ b s := by
  rw [(D.frame j).det_change (D.frame i) b a,D.matrix_change,LinearMap.det_toMatrix]

end WeightCocycle
end
end RationalCurves
