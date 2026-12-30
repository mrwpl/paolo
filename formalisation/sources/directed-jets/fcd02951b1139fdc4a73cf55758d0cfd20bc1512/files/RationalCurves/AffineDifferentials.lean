import RationalCurves.ChooseDifferentials
import RationalCurves.DifferentialEvaluation
import RationalCurves.AdaptedFrames

/-! Actual section functions span the relative differentials on affine
charts. Restricting to a coframed subbundle surjects on covectors. -/

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Module Opposite
open RationalCurves.Pfaffian
universe u
namespace RationalCurves.EtaleChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X S : Scheme.{u}} (p : X ⟶ S) {V : X.Modules}
  {U B : X.Opens} {A : S.Opens} {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)}

theorem differential_span (a : U ≤ p ⁻¹ᵁ A) (hA : IsAffineOpen A) (hU : IsAffineOpen U) :
    Submodule.span Γ(X,U) (Set.range (Tangent.d p (U := U))) = ⊤ := by
  letI := (p.appLE A U a).hom.toAlgebra
  let e := Omega_appIso p hA hU a
  have h : ⇑e.symm ∘ KaehlerDifferential.D Γ(S,A) Γ(X,U) = Tangent.d p (U := U) := by
    funext t
    apply e.injective
    rw [Function.comp_apply,LinearEquiv.apply_symm_apply]
    exact (Omega_appIso_d p hA hU a t).symm
  rw [← h, Set.range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span e.symm.toLinearMap,
    KaehlerDifferential.span_range_derivation, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.symm.surjective

variable {p}

def restrictDirections (F : SplitFrame i U r) :
    Γ(Omega p,U) →ₗ[Γ(X,U)] (Fin r → Γ(X,U)) :=
  LinearMap.pi fun j => dualPair (i.app U (F.fields.basis U le_rfl j)) le_rfl

theorem restrictDirections_apply (F : SplitFrame i U r) (x : Γ(Omega p,U)) (j : Fin r) :
    restrictDirections F x j = pair i x (F.fields.basis U le_rfl j) := rfl

theorem directions_onto (F : SplitFrame i U r) :
    Function.Surjective (restrictDirections F) := by
  intro w
  refine ⟨∑ j, w j • F.coframe j,?_⟩
  ext j
  rw [map_sum, Finset.sum_apply]
  simp only [_root_.map_smul, Pi.smul_apply, smul_eq_mul]
  simp [restrictDirections_apply, F.delta, mul_ite]

theorem d_coordinates_span (G : BundleFrame (Omega p) U (Fin n))
    (a : U ≤ p ⁻¹ᵁ A) (hA : IsAffineOpen A) (hU : IsAffineOpen U) :
    Submodule.span Γ(X,U) (Set.range
      ((G.basis U le_rfl).equivFun ∘ Tangent.d p (U := U))) = ⊤ := by
  rw [Set.range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span,
    differential_span p a hA hU, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (G.basis U le_rfl).equivFun.surjective

end
end RationalCurves.EtaleChart
