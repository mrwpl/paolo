import RationalCurves.SheafFrames
import RationalCurves.TensorRestriction

/-!
# The weighted direct sum on trivializing opens

The values are the actual direct sums of tensor products of powers of the
degree-one submodule of the symmetric algebra of the dual. On any such open
the restriction in compatible frames is independent of the frames.
-/

open CategoryTheory Opposite AlgebraicGeometry Module
open scoped Classical
universe u
namespace RationalCurves.Weights
noncomputable section
set_option maxHeartbeats 650000

variable {X : Scheme.{u}} {M : X.Modules} {U A B C : X.Opens} {k r : ℕ} [NeZero k]
  (W : Weights k) (m : ℕ)

abbrev localSum (M : X.Modules) (m : ℕ) (A : X.Opens) :=
  W.polynomialBundleFibre m Γ(X,A) Γ(M,A)

def sumRes (a : RankOn M A r) (h : B ≤ A) :
    W.localSum M m A →ₛₗ[restriction (X := X) h] W.localSum M m B :=
  W.tensorRestrict (restriction (X := X) h)
    ((Classical.choice a).basis A le_rfl) ((Classical.choice a).basis B h) m

theorem sumRes_in_frame (a : RankOn M A r) (h : B ≤ A)
    (b : BundleFrame M U (Fin r)) (i : A ≤ U) :
    W.sumRes m a h = W.tensorRestrict (restriction (X := X) h)
      (b.basis A i) (b.basis B (h.trans i)) m :=
  W.tensorRestrict_independent _ _ _ m _ _ (sectionRes M h)
    ((Classical.choice a).compat le_rfl h) (b.compat i h)

theorem sumRes_map (a : RankOn M A r) (h : B ≤ A)
    (b : BundleFrame M U (Fin r)) (i : A ≤ U) (v : W.localSum M m A) :
    (W.tensorEquiv m (b.basis B (h.trans i)) (W.sumRes m a h v)).val =
      MvPolynomial.map (restriction (X := X) h) (W.tensorEquiv m (b.basis A i) v).val := by
  exact (congrArg (fun w => (W.tensorEquiv m (b.basis _ (h.trans i)) w).val)
    (LinearMap.congr_fun (W.sumRes_in_frame m a h b i) v)).trans
      (W.tensorRestrict_val _ (b.basis _ i) (b.basis _ (h.trans i)) m v)

theorem sumRes_id (a : RankOn M A r) (v : W.localSum M m A) :
    W.sumRes m a le_rfl v = v := by
  apply (W.tensorEquiv m ((Classical.choice a).basis A le_rfl)).injective
  apply Subtype.ext
  refine (W.sumRes_map m a le_rfl (Classical.choice a) le_rfl v).trans ?_
  rw [ring_res_id, MvPolynomial.map_id]

theorem sumRes_comp (a : RankOn M A r) (g : C ≤ B) (h : B ≤ A)
    (v : W.localSum M m A) :
    W.sumRes m (a.mono h) g (W.sumRes m a h v) = W.sumRes m a (g.trans h) v := by
  apply (W.tensorEquiv m ((Classical.choice a).basis C (g.trans h))).injective
  apply Subtype.ext
  let b := Classical.choice a
  refine (W.sumRes_map m (a.mono h) g b h _).trans ?_
  refine Eq.trans (congrArg (MvPolynomial.map (restriction (X := X) g))
    (W.sumRes_map m a h b le_rfl v)) ?_
  refine Eq.trans ?_ (W.sumRes_map m a (g.trans h) b le_rfl v).symm
  rw [MvPolynomial.map_map, ring_res_res]

end
end RationalCurves.Weights
