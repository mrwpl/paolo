import RationalCurves.LinearChart

/-! All blocks have the same first variation in the coordinates dual
to the selected relative differentials. -/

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

def slope (a : Fin r) (x : Γ(X,c.domain)) :=
  c.σ (c.restrictedBasis.repr (restrictDirections c.vectors (Tangent.d p x)) a)

theorem slope_u (a b : Fin r) :
    c.slope a (c.u b) = if a = b then 1 else 0 := by
  unfold slope u
  rw [c.center_d,← show c.restrictedBasis b =
    restrictDirections c.vectors (c.basis (c.selected b)) from c.restrictedBasis_apply b]
  simp [Module.Basis.repr_self,Finsupp.single_apply,apply_ite c.σ,eq_comm]

theorem slope_w (a : Fin r) (j : c.Transverse) :
    c.slope a (c.w j) = c.σ (c.L j a) := by
  unfold slope w
  rw [c.center_d]
  rfl

include e hf in
theorem variation (q : Fin k) (a : Fin r)
    (hu : IsEmpty c.Transverse ∨ ∀ j < k, IsUnit (j+1 : Γ(S,c.base))) (x : Γ(X,c.domain)) :
    linearAt (q,a) (term (f x) q.succ) = c.slope a x := by
  obtain ⟨z,hz,hx⟩ := c.linear_directed e hf (q,a) hu
  obtain ⟨v,hv⟩ := (c.factors z).mp hz
  have vb (b : Fin r) : v (c.restrictedBasis b) = if a = b then 1 else 0 := by
    rw [c.restrictedBasis_apply,row,← c.center_d,← hv,hx]
    exact c.linear_free e hf q a b
  rw [← hx,hv,evaluate_basis c.σ c.restrictedBasis v]
  simp [vb,slope]

include e hf in
theorem variation_transverse (q : Fin k) (a : Fin r)
    (hu : ∀ j < k, IsUnit (j+1 : Γ(S,c.base))) (j : c.Transverse) :
    linearAt (q,a) (term (f (c.w j)) q.succ) = c.σ (c.L j a) :=
  (c.variation e hf q a (.inr hu) _).trans (c.slope_w _ _)

end
end RationalCurves.EtaleChart.Coordinates
