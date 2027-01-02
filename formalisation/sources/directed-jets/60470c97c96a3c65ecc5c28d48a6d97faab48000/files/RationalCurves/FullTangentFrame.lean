import RationalCurves.UpstairsSplitCover

/-! When the input is the full tangent bundle, no transverse equations
remain. The rank calculation uses the actual frame of relative forms. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000

namespace BundleFrame

variable {X : Scheme.{u}} {T : X.Modules} {U : X.Opens} {r : ℕ}
  (F : BundleFrame T U (Fin r))

theorem covector_independent : LinearIndependent Γ(X,U) F.covector := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro w h j
  have t := congrArg (pairing (F.basis U le_rfl j)) h
  rw [map_sum,map_zero] at t
  have h' (a : Fin r) : pairing (F.basis U le_rfl j) (F.covector a) =
      if a = j then 1 else 0 := F.covector_duality _ _ _
  simpa only [_root_.map_smul,h',smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] using t

theorem covector_span : ⊤ ≤ Submodule.span Γ(X,U) (Set.range F.covector) := by
  intro t _
  rw [← F.covector_expansion t]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

def dualBasis : Basis (Fin r) Γ(X,U) Γ(dualSheaf T,U) :=
  Basis.mk F.covector_independent F.covector_span

theorem dualBasis_apply (a : Fin r) : F.dualBasis a = F.covector a :=
  by simp [dualBasis]

def dual : BundleFrame (dualSheaf T) U (Fin r) where
  basis _ h := (F.restrict h).dualBasis
  compat a h j := by
    rw [dualBasis_apply,dualBasis_apply]
    apply dualSheaf_ext
    intro B b
    rw [dualPair_res_left]
    rfl

end BundleFrame

theorem full_split {X S : Scheme.{u}} (p : X ⟶ S) (n : ℕ)
    [SmoothOfRelativeDimension n p] (x : X) :
    x ∈ Pfaffian.splitOpen (𝟙 (Tangent.fields p)) n := by
  obtain ⟨U,hU,⟨G⟩⟩ := omegaRank p n x
  refine Pfaffian.mem_split.mpr ⟨U,hU,Pfaffian.of_split G G.dual ?_⟩
  exact ⟨LinearMap.id,fun _ => rfl⟩

end
end RationalCurves
