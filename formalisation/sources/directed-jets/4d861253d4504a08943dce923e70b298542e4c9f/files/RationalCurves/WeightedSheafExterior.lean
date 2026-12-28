import RationalCurves.WeightedTensorSheaf
import RationalCurves.ExteriorSheafFrames

/-! Rank and determinant transition for the sheaf of weighted tensors. -/

open CategoryTheory AlgebraicGeometry Module Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped Classical
universe u
namespace RationalCurves.Weights
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem det_transported {R M T P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] [AddCommGroup P] [Module R P]
    {n : ℕ} (d : Basis (Fin n) R P) (e : T ≃ₗ[R] M) (p q : T ≃ₗ[R] P) :
    ((d.map (q.symm.trans e)).toMatrix (d.map (p.symm.trans e))).det =
      LinearMap.det (p.symm.trans q).toLinearMap := by
  rw [← LinearMap.det_toMatrix d]
  congr 1
  ext i j
  rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  change d.repr (q (e.symm (e (p.symm (d j))))) i = d.repr (q (p.symm (d j))) i
  rw [LinearEquiv.symm_apply_apply]

variable {X : Scheme.{u}} {M : X.Modules} {U V A B : X.Opens} {k r : ℕ} [NeZero k]
  (W : Weights k) (m : ℕ)

def tensorSection (a : RankOn M A r) :
    W.localSum M m A ≃ₗ[Γ(X,A)] Γ(W.weightedSheaf M r m,A) :=
  (W.evaluate m a).symm.trans
    ((W.polynomialCoordinates m (Classical.choice a)).unitEquiv (le_refl A))

theorem tensorSection_res (a : RankOn M A r) (h : B ≤ A) (v : W.localSum M m A) :
    (W.weightedSheaf M r m).res h (W.tensorSection m a v) =
      W.tensorSection m (a.mono h) (W.sumRes m a h v) := by
  refine (sheafUnit_res (W.tensorPresheaf M r m) h ((W.evaluate m a).symm v)).trans ?_
  refine congrArg (sheafUnit (W.tensorPresheaf M r m) B) ?_
  change W.extensionRes M r m h (fun _ => v) = fun _ => W.sumRes m a h v
  funext ⟨b⟩
  exact W.extension_apply M r m h (fun _ => v) a b

def weightedFrame [NeZero r] (b : BundleFrame M U (Fin r)) :
    BundleFrame (W.weightedSheaf M r m) U (Fin (W.count r m)) where
  basis A a := (W.monomialFrame m Γ(X,A) r).map
    ((W.tensorEquiv m (b.basis A a)).symm.trans (W.tensorSection m ⟨b.restrict a⟩))
  compat a h i := by
    rename_i A B
    let e : RankOn M A r := ⟨b.restrict a⟩
    let d := W.monomialFrame m Γ(X,A) r i
    let v := (W.tensorEquiv m (b.basis A a)).symm d
    refine (W.tensorSection_res m e h v).trans ?_
    refine congrArg (W.tensorSection m (e.mono h)) ?_
    apply (W.tensorEquiv m (b.basis B (h.trans a))).injective
    refine Eq.trans (show W.tensorEquiv m (b.basis B (h.trans a)) (W.sumRes m e h v) =
        W.restrictPolynomial (restriction (X := X) h) m r (W.tensorEquiv m (b.basis A a) v) from
      Subtype.ext (W.sumRes_map m e h b a v)) ?_
    refine Eq.trans (congrArg (W.restrictPolynomial (restriction (X := X) h) m r)
      ((W.tensorEquiv m (b.basis A a)).apply_symm_apply d)) ?_
    exact (W.restrictMonomialFrame (restriction (X := X) h) m i).trans
      ((W.tensorEquiv m (b.basis B (h.trans a))).apply_symm_apply _).symm

theorem weightedRank [NeZero r] (hr : BundleRank M r) :
    BundleRank (W.weightedSheaf M r m) (W.count r m) := by
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := hr x
  exact ⟨U,hx,⟨W.weightedFrame m b⟩⟩

theorem weighted_det_change [NeZero r]
    (b : BundleFrame M U (Fin r)) (c : BundleFrame M V (Fin r))
    (a : A ≤ U) (d : A ≤ V)
    (s : Γ(moduleExteriorPower X (W.weightedSheaf M r m) (W.count r m),A)) :
    (W.weightedFrame m c).detChart.coord A d s =
      ((b.basis A a).toMatrix (c.basis A d)).det ^ W.exponent r m *
        (W.weightedFrame m b).detChart.coord A a s := by
  refine ((W.weightedFrame m b).det_change (W.weightedFrame m c) a d s).trans ?_
  refine congrArg (fun z => z * (W.weightedFrame m b).detChart.coord A a s) ?_
  exact (det_transported (W.monomialFrame m Γ(X,A) r) (W.tensorSection m ⟨b.restrict a⟩)
    (W.tensorEquiv m (b.basis A a)) (W.tensorEquiv m (c.basis A d))).trans
      (W.tensor_det (b.basis A a) (c.basis A d) m)

end
end RationalCurves.Weights
