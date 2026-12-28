import RationalCurves.AmbientSurjection

/-! On the subbundle locus a local frame of vector fields has a dual
system of cotangent sections. Only this open is used for surjectivity. -/

open CategoryTheory AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {Y P S : Scheme.{u}} {T V : Y.Modules} {U A B : Y.Opens} {r : ℕ}

structure SplitFrame (i : V ⟶ dualSheaf T) (U : Y.Opens) (r : ℕ) where
  fields : BundleFrame V U (Fin r)
  coframe : Fin r → Γ(T,U)
  delta : ∀ a b, pair i (coframe a) (fields.basis U le_rfl b) =
    if a = b then 1 else 0

variable {i : V ⟶ dualSheaf T} (F : SplitFrame i U r)

theorem SplitFrame.duality (h : A ≤ U) (a b : Fin r) :
    dualPair (i.app A (F.fields.basis A h b)) le_rfl (T.res h (F.coframe a)) =
      if a = b then 1 else 0 := by
  change pair i (T.res h (F.coframe a)) (F.fields.basis A h b) = _
  rw [← F.fields.compat le_rfl h, pair_res, F.delta]
  split <;> simp

def SplitFrame.lift (h : A ≤ U) (p : Γ(dualSheaf V,A)) : Γ(T,A) :=
  ∑ a, dualPair p le_rfl (F.fields.basis A h a) • T.res h (F.coframe a)

theorem SplitFrame.lift_spec (h : A ≤ U) (p : Γ(dualSheaf V,A)) :
    (transpose i).app A (F.lift h p) = p := by
  apply dualSheaf_ext
  intro B g
  refine (F.fields.basis B (g.trans h)).ext (fun b => ?_)
  change dualPair (i.app B (F.fields.basis B (g.trans h) b)) le_rfl
      (sectionRes T g (F.lift h p)) = _
  unfold lift
  rw [map_sum, map_sum]
  simp only [map_smulₛₗ, _root_.map_smul, smul_eq_mul]
  have hba (a : Fin r) :
      dualPair (i.app B (F.fields.basis B (g.trans h) b)) le_rfl
        (sectionRes T g (T.res h (F.coframe a))) = if a = b then 1 else 0 := by
    change dualPair _ _ (T.res g _) = _
    rw [T.res_res, F.duality]
  simp only [hba, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← F.fields.compat h g b]
  exact (dualPair_res p g le_rfl _).symm

include F in
theorem SplitFrame.surjective (h : A ≤ U) : Function.Surjective ((transpose i).app A) :=
  fun p => ⟨F.lift h p,F.lift_spec h p⟩

theorem restriction_surjective [IsAffine S] (p : P ⟶ S) (q : Y ⟶ S)
    (j : Y ⟶ P) [IsClosedImmersion j] (hj : j ≫ p = q) {i : V ⟶ dualSheaf (Omega q)}
    (E : SplitFrame i U r) {W : P.Opens} (hW : IsAffineOpen W) (h : j ⁻¹ᵁ W ≤ U) :
    Function.Surjective ((restrictCovectors p q j hj i).app W) :=
  (E.surjective h).comp (differential_surjective p q j hj hW)

end
end RationalCurves.Pfaffian
