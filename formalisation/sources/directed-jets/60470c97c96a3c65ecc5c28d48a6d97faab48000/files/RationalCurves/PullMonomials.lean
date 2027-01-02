import RationalCurves.DirectedPushQuotient

/-! Coordinates in a pulled-back jet frame. Extension of scalars
in the coefficients uses each monomial basis, without any
flatness assumption on the base change. -/

open AlgebraicGeometry CategoryTheory Module AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u v
namespace RationalCurves.WeightCocycle
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200

variable {X Y : Scheme.{u}} {I : Type v} {k r m : ℕ} [NeZero k] [NeZero r]
    {U : Charts X I} {W : Weights k} (D : WeightCocycle U W r m)
    (i : I) (g : Y ⟶ X) {A : Y.Opens} (a : A ≤ g ⁻¹ᵁ U.domain i)

def onPull :
    Γ((Scheme.Modules.pullback g).obj D.sheaf,A) ≃ₗ[Γ(Y,A)] W.space Γ(Y,A) r m :=
  (((D.frame i).pullFrame g).basis A a).equiv (W.monomialFrame m Γ(Y,A) r) (Equiv.refl _)

theorem onPull_basis (j : Fin (W.count r m)) :
    D.onPull i g a (((D.frame i).pullFrame g).basis A a j) =
      W.monomialFrame m Γ(Y,A) r j := Basis.equiv_apply _ _ _ _

theorem onPull_realize (p : W.space Γ(X,U.domain i) r m) :
    D.onPull i g a (pullbackSectionsOn g D.sheaf _ A a (D.realize i le_rfl p)) =
      W.restrictPolynomial (g.appLE (U.domain i) A a).hom m r p := by
  let σ := (g.appLE (U.domain i) A a).hom
  let t : W.space Γ(X,U.domain i) r m →ₛₗ[σ] W.space Γ(Y,A) r m :=
    { toFun := fun q => D.onPull i g a (pullbackSectionsOn g D.sheaf _ A a (D.realize i le_rfl q))
      map_add' := by intros; rw [map_add,map_add,map_add]
      map_smul' := by intros; rw [_root_.map_smul,pullbackSectionsOn_smul_native,_root_.map_smul] }
  suffices t = W.restrictPolynomial σ m r from DFunLike.congr_fun this p
  apply (W.monomialFrame m Γ(X,U.domain i) r).ext
  intro j
  rw [Weights.restrictMonomialFrame]
  have h := D.onPull_basis i g a j
  rw [BundleFrame.pullFrame_basis] at h
  simp only [frame,Basis.map_apply] at h
  exact h

end
end RationalCurves.WeightCocycle
