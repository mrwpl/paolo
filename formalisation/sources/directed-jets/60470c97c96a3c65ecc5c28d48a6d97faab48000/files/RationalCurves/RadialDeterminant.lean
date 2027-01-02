import RationalCurves.RadialFrames
import RationalCurves.RadialSequence
import RationalCurves.WeightedDeterminantLine

/-! The distinguished line in the radial sequence contributes determinant one. -/

open Module Submodule
namespace RationalCurves.Radial
noncomputable section

variable {R E V : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup V] [Module R V] {d : ℕ} {i : R →ₗ[R] E} {p : E →ₗ[R] V}
  {b c : Basis (Fin d) R V}

theorem Lifts.det (a : Lifts i p b) (a' : Lifts i p c)
    (hi : Function.Injective i) (ex : Function.Exact i p) :
    ((a.frame hi ex).toMatrix (a'.frame hi ex)).det = (b.toMatrix c).det := by
  let A := (a.frame hi ex).toMatrix (a'.frame hi ex)
  have hzero (j : Fin (d+1)) : A j 0 = if 0 = j then 1 else 0 := by
    rw [show A j 0 = (a.frame hi ex).repr (a'.frame hi ex 0) j from rfl,
      a'.frame_zero, ← a.frame_zero hi ex, Basis.repr_self_apply]
  have hblock : A.submatrix Fin.succ Fin.succ = b.toMatrix c := by
    ext s t
    change (a.frame hi ex).repr (a'.frame hi ex t.succ) s.succ = _
    rw [a.frame_coord, a'.frame_succ]
    rfl
  change A.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hn (x : Fin d) : (0 : Fin (d+1)) ≠ x.succ := Ne.symm x.succ_ne_zero
  simp [hzero, hblock, hn]

def Lifts.line (a : Lifts i p b) (hi : Function.Injective i) (ex : Function.Exact i p) :
    (⋀[R]^(d+1) E) ≃ₗ[R] (⋀[R]^d V) :=
  (Weights.topFrame (a.frame hi ex)).trans (Weights.topFrame b).symm

theorem Lifts.line_independent (a : Lifts i p b) (a' : Lifts i p c)
    (hi : Function.Injective i) (ex : Function.Exact i p) :
    a.line hi ex = a'.line hi ex := by
  apply Weights.same_line_transition _ _ _ _ (c.toMatrix b).det
  · intro v
    rw [Weights.topFrame_change (a.frame hi ex) (a'.frame hi ex), a'.det]
  · exact Weights.topFrame_change b c

theorem Lifts.line_generator (a : Lifts i p b)
    (hi : Function.Injective i) (ex : Function.Exact i p) :
    a.line hi ex (exteriorPower.ιMulti R (d+1) a.v) = exteriorPower.ιMulti R d b := by
  apply (Weights.topFrame b).injective
  rw [line, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Weights.topFrame_apply,
    Weights.topFrame_apply, ← show ⇑(a.frame hi ex) = a.v from Basis.coe_mk _ _,
    Basis.toMatrix_self, Basis.toMatrix_self, Matrix.det_one, Matrix.det_one]

open scoped TensorProduct RationalCurves.Weights

variable {k : ℕ} [NeZero k] (W : Weights k) (m : ℕ)

/-- Combine the weighted lemma with the radial line, in a local frame.
The target uses det(V), although the polynomial module uses E. -/
def Lifts.weighted (a : Lifts i p b) (hi : Function.Injective i) (ex : Function.Exact i p) :
    (⋀[R]^(W.count (d+1) m) (W.polynomialBundleFibre m R E)) ≃ₗ[R]
      (⨂[R] _ : Fin (W.exponent (d+1) m), Dual R (⋀[R]^d V)) :=
  (W.determinantLine m (a.frame hi ex)).trans
    (PiTensorProduct.congr (fun _ : Fin (W.exponent (d+1) m) => (a.line hi ex).symm.dualMap))

theorem Lifts.weighted_independent (a : Lifts i p b) (a' : Lifts i p c)
    (hi : Function.Injective i) (ex : Function.Exact i p) :
    a.weighted W m hi ex = a'.weighted W m hi ex := by
  unfold weighted
  rw [W.determinantLine_independent m (a.frame hi ex) (a'.frame hi ex),
    a.line_independent a' hi ex]

open EulerForm
variable {K I : Type*} [Field K] {z : I → K} (D : Submodule K (I → K))
  (V' : Submodule K (EulerQuotient z))

def radialLine (hz : z ∈ D) (hne : z ≠ 0) (hV : V' ≤ D.map (K ∙ z).mkQ)
    (b : Basis (Fin d) K V') :
    (⋀[K]^(d+1) ↥(lifted D V')) ≃ₗ[K] (⋀[K]^d ↥V') :=
  (lifts (radialMap D V' hz) (project D V') (project_onto D V' hV) b).line
    (radial_injective D V' hz hne) (radial_exact D V' hz)

theorem radialLine_independent (hz : z ∈ D) (hne : z ≠ 0) (hV : V' ≤ D.map (K ∙ z).mkQ)
    (b c : Basis (Fin d) K V') :
    radialLine D V' hz hne hV b = radialLine D V' hz hne hV c :=
  Lifts.line_independent _ _ _ _

end
end RationalCurves.Radial
