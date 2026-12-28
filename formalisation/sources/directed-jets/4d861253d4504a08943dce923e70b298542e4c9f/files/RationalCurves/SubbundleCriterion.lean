import RationalCurves.CovectorProjection

/-! A pointwise criterion for membership in the subbundle on the
split locus, with a distinct proof in the full tangent case. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {V T : X.Modules} {i : V ⟶ dualSheaf T}
  {n r : ℕ} {U : X.Opens} {F : Type*} [Field F] {g : Γ(X,U) →+* F}

theorem expand_on_frame (c : SplitFrame i U r)
    (z : Γ(T,U) →ₛₗ[g] F) (h : ∀ w, (transpose i).app U w = 0 → z w = 0)
    (w : Γ(T,U)) :
    z w = ∑ j, g (pair i w (c.fields.basis U le_rfl j)) * z (c.coframe j) := by
  have e := h _ (c.residual_zero w)
  simp only [SplitFrame.residual, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.smulRight_apply, map_sub, map_sum, map_smulₛₗ,
    smul_eq_mul, sub_eq_zero] at e
  exact e

theorem full_kernel [IsIso i] (B : BundleFrame T U (Fin n)) (w : Γ(T,U))
    (h : (transpose i).app U w = 0) : w = 0 := by
  apply (B.basis U le_rfl).repr.injective
  rw [map_zero]
  ext a
  have e := at_self w h ((inv i).app U (B.covector a))
  have he : i.app U ((inv i).app U (B.covector a)) = B.covector a := by
    change (inv i ≫ i).app U (B.covector a) = _
    rw [IsIso.inv_hom_id]
    rfl
  rw [he,B.coordinate] at e
  exact e
end
end RationalCurves.Pfaffian
