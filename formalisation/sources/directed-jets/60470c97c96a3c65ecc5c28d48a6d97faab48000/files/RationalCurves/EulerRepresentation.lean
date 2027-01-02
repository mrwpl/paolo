import RationalCurves.ChartFrames
import RationalCurves.AmbientKernel

/-! The polynomial in the twisted Euler sequence for a map O(-δ) → Ω.
We use the normalized chart coefficients, recover them by derivations at
the common generic point and descend to the original polynomial ring. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
universe u
namespace RationalCurves.Projective
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {K : Type u} [Field K] {N e : ℕ}

theorem intersection_affine (K : Type u) [Field K] {N : ℕ} (i j : Fin (N+1)) :
    IsAffineOpen (D K i ⊓ D K j) := by
  change IsAffineOpen (Proj.basicOpen (grading K N) (X i) ⊓ Proj.basicOpen (grading K N) (X j))
  rw [← Proj.basicOpen_mul]
  exact Proj.isAffineOpen_basicOpen _ _
    ((isHomogeneous_X K i).mul (isHomogeneous_X K j)) (by decide : 0 < 1 + 1)

variable (ω : negLine K N (e+1) ⟶ cot K N)

def chartForm (i : Fin (N+1)) : Γ(cot K N,D K i) :=
  ω.app _ (inverseFrame K (e+1) i)

variable (c : ∀ i : Fin (N+1), Fin (N+1) → Γ(ProjectiveSpace N K,D K i))
  (hr : ∀ i, ∑ a, c i a * ratio K i a = 0)
  (hw : ∀ i, ∑ a, c i a • diff (ratio K i a) = chartForm ω i)

include hr hw in
theorem chart_transition (i j a : Fin (N+1)) :
    z K i ^ e * atPrime (origin_mem K i) (c i a) =
      z K j ^ e * atPrime (origin_mem K j) (c j a) := by
  let A := D K i ⊓ D K j
  have ha : originPrime K N ∈ A := ⟨origin_mem K i, origin_mem K j⟩
  have hA : IsAffineOpen A := intersection_affine K i j
  have hi : A ≤ D K i := inf_le_left
  have hj : A ≤ D K j := inf_le_right
  obtain ⟨r,hr',he⟩ := negFrame_scale ha (e+1) i j hi hj
  have hres : sectionRes (cot K N) hi (chartForm ω i) =
      r • sectionRes (cot K N) hj (chartForm ω j) := by
    change (cot K N).res hi (ω.app _ _) = r • (cot K N).res hj (ω.app _ _)
    rw [← Pfaffian.res_apply, ← Pfaffian.res_apply, ← hr', Scheme.Modules.Hom.app_smul]
  rw [← testForm_coordinate hA ha i a hi _ _ (hr i) (hw i),
      ← testForm_coordinate hA ha j a hj _ _ (hr j) (hw j),
      hres, map_smulₛₗ, smul_eq_mul, ← mul_assoc, ← pow_succ, ← mul_assoc, he,
      pow_succ, mul_assoc]

theorem represent (ω : negLine K N (e+1) ⟶ cot K N) :
    ∃ p : EulerForm K (Fin (N+1)) e, ∀ i : Fin (N+1),
      ∑ a, divided i (p.coeff a) (p.homogeneous a) • diff (ratio K i a) =
        ω.app _ (inverseFrame K (e+1) i) := by
  classical
  choose c hr hw using fun i => chart_expansion i (chartForm ω i)
  let r := fraction K N
  let v := fun i a => atPrime (origin_mem K i) (c i a)
  have hf (i a) : ∃ n : ℕ, ∃ p : Coord K N,
      p.IsHomogeneous n ∧ r p = r (X i)^n * v i a := by
    obtain ⟨n,p,hp,he⟩ := chart_fraction i (c i a)
    refine ⟨n,p,hp,?_⟩
    unfold v
    rw [← he, atPrime_divided]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (z_ne K i))).symm
  have hz (i) : ∑ a, v i a * (r (X a) / r (X i)) = 0 := by
    have h := congrArg (atPrime (origin_mem K i)) (hr i)
    simpa only [map_sum, map_mul, map_zero, ratio_eval, z, r, v] using h
  obtain ⟨p,hp⟩ := chart_descent r (IsFractionRing.injective _ _)
    v hf hz (chart_transition ω c hr hw)
  refine ⟨p,fun i => ?_⟩
  refine Eq.trans ?_ (hw i)
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  apply atPrime_injective K i
  rw [atPrime_divided]
  exact (div_eq_iff (pow_ne_zero _ (z_ne K i))).mpr ((hp i a).trans (mul_comm _ _))

end
end RationalCurves.Projective
