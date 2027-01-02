import RationalCurves.ScalingChartArcs
import RationalCurves.LinearGraph

/-! Extract the differential of every coefficient on the actual étale
neighbourhood. The calculation is along the whole base of the chart. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Jets
universe u
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r k : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)
  {f : Γ(X,c.domain) →+* Trunc (Parameters k (Fin r) Γ(S,c.base)) (k+1)}
  (e : s ≫ p = 𝟙 S) (hf : c.Universal f)
open MvPolynomial

include e hf in
theorem specializes (x : Γ(X,c.domain)) : Specializes (f x) (c.σ x) := by
  intro j
  by_cases hj : j = 0
  · subst j
    rw [term_center, hf.1.1.2, constantCoeff_C, Fin.val_zero, if_pos rfl]
  · have h : 0 ≠ j.val := fun he => hj (Fin.ext he.symm)
    rw [const_weight (c.coefficient_weight e hf x j) h,if_neg (Ne.symm h)]

include e hf in
theorem linear_free (q : Fin k) (a b : Fin r) :
    linearAt (q,a) (term (f (c.u b)) q.succ) = if a = b then 1 else 0 := by
  have h : term (f (c.u b)) q.succ = MvPolynomial.X (q,b) := by
    change Jets.block (f ∘ c.u) (q,b) = _
    rw [c.free_raw hf,block_raw]
  rw [h,linearAt_X]
  simp

include e hf in
theorem linear_differential (a : Fin k × Fin r) :
    ∃ z : Γ(Omega p,c.domain) →ₛₗ[c.σ] Γ(S,c.base), ∀ x,
      z (Tangent.d p x) = linearAt a (term (f x) a.1.succ) := by
  letI := c.φ.toAlgebra
  obtain ⟨z,hz⟩ := differential_exists (D := Γ(S,c.base)) c.σ f
    (c.specializes e hf) (fun d => by
      change f (c.φ d) = reduce _ (Polynomial.C (C (c.σ (c.φ d))))
      rw [hf.1.1.1,c.retract e]) a a.1.succ
  refine ⟨z.comp c.formsIso.toLinearMap,fun x => ?_⟩
  change z (Omega_appIso p c.baseAffine c.affine c.overBase (Tangent.d p x)) = _
  rw [Omega_appIso_d]
  exact hz _

include e hf in
theorem linear_directed (a : Fin k × Fin r)
    (hu : IsEmpty c.Transverse ∨ ∀ j < k, IsUnit (j+1 : Γ(S,c.base))) :
    ∃ z : Γ(Omega p,c.domain) →ₛₗ[c.σ] Γ(S,c.base), c.Directed z ∧ ∀ x,
      z (Tangent.d p x) = linearAt a (term (f x) a.1.succ) := by
  obtain ⟨z,hz⟩ := c.linear_differential e hf a
  refine ⟨z,(c.graph z).mpr (fun j => ?_),hz⟩
  rcases hu with h|h
  · exact isEmptyElim j
  simp only [hz]
  exact linear_graph a a.1 (h _ a.1.isLt) _ (fun b => f (c.L j b))
    (fun b => f (c.u b)) _ _ (fun b => c.specializes e hf (c.L j b))
    (fun b => c.specializes e hf (c.u b)) (((c.directed_iff _ _).mp hf.1).2 j)

end
end RationalCurves.EtaleChart.Coordinates
