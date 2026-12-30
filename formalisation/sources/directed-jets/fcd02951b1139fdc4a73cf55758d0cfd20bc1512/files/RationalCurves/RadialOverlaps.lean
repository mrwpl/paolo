import RationalCurves.RadialDeterminant
import RationalCurves.DirectedJetDeterminants

/-!
# Radial and nonlinear transitions on a cover

Version 13, lines 204–212 and 341–360. Matrices in frames adapted to
the radial sequence fix the first column and have the quotient matrix
as their lower right block. Their first row is otherwise unrestricted.
-/

open Module Matrix AlgebraicGeometry
open scoped Classical
namespace RationalCurves
noncomputable section

variable {d : ℕ} {R : Type*} [CommRing R]

structure Adapted (A : Matrix (Fin (d+1)) (Fin (d+1)) R)
    (B : Matrix (Fin d) (Fin d) R) : Prop where
  radial : ∀ j, A j 0 = if 0 = j then 1 else 0
  quotient : ∀ i j : Fin d, A i.succ j.succ = B i j

theorem Radial.Lifts.adapted {E V : Type*} [AddCommGroup E] [Module R E]
    [AddCommGroup V] [Module R V] {i : R →ₗ[R] E} {p : E →ₗ[R] V}
    {b c : Basis (Fin d) R V} (a : Radial.Lifts i p b) (a' : Radial.Lifts i p c)
    (hi : Function.Injective i) (ex : Function.Exact i p) :
    Adapted ((a.frame hi ex).toMatrix (a'.frame hi ex)) (b.toMatrix c) := by
  constructor
  · intro j
    rw [Basis.toMatrix_apply, a'.frame_zero, ← a.frame_zero hi ex, Basis.repr_self_apply]
  · intro s t
    rw [Basis.toMatrix_apply, a.frame_coord, a'.frame_succ]
    rfl

theorem Adapted.det {A : Matrix (Fin (d+1)) (Fin (d+1)) R}
    {B : Matrix (Fin d) (Fin d) R} (h : Adapted A B) : A.det = B.det := by
  have hblock : A.submatrix Fin.succ Fin.succ = B := Matrix.ext h.quotient
  have hn (x : Fin d) : (0 : Fin (d+1)) ≠ x.succ := Ne.symm x.succ_ne_zero
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h.radial, hblock, hn]

variable {X : Scheme} {J : Type*} {U : Charts X J}
  (E : Frames U (Fin (d+1))) (V : Frames U (Fin d))

theorem Frames.radial_det
    (ha : ∀ i j A hi hj, Adapted (E.change i j A hi hj).val (V.change i j A hi hj).val) :
    E.det = V.det := by
  apply LineFrames.ext
  funext i j A hi hj
  exact Units.ext (ha i j A hi hj).det

namespace Weights

variable {k r : ℕ} [NeZero k] (W : Weights k) (m : ℕ)

theorem nonlinear_top [NeZero r] (g : GL (Fin r) R) (Φ : W.Correction r R) :
    exteriorPower.map (W.count r m) (W.correctedPull m g Φ) =
      (g.det ^ (-(W.exponent r m : ℤ)) : Rˣ).val • LinearMap.id := by
  rw [top_map (W.monomialFrame m R r), W.nonlinear_determinant]

theorem directed_det (F : Frames U (W.Mon (d+1) m))
    (ha : ∀ i j A hi hj, Adapted (E.change i j A hi hj).val (V.change i j A hi hj).val)
    (hc : ∀ i j A hi hj, ∃ Ψ : W.Correction (d+1) Γ(X, A),
      (F.change i j A hi hj).val = W.correctedMatrix m (E.change i j A hi hj) Ψ) :
    F.det = V.det.power (-(W.exponent (d+1) m : ℤ)) := by
  rw [W.nonlinear_overlap m E F hc, E.radial_det V ha]

end Weights
end
end RationalCurves
