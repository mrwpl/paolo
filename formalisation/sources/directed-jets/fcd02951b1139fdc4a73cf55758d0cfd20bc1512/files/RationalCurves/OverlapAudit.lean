import RationalCurves.RadialOverlaps

/-!
# Expanded determinant comparison on arbitrary subopens of a chart overlap

The two geometric inputs are displayed as entrywise transition rules.
No determinant comparison is assumed.
-/

open Matrix MvPolynomial AlgebraicGeometry
open scoped Classical
namespace RationalCurves.Weights

variable {k d : ℕ} [NeZero k] (W : Weights k) (m : ℕ)
  {X : Scheme} {J : Type*} {U : Charts X J}
  (E : Frames U (Fin (d+1))) (V : Frames U (Fin d)) (F : Frames U (W.Mon (d+1) m))

theorem directed_overlap_checked
    (ha : ∀ i j A hi hj,
      (∀ t, (E.change i j A hi hj).val t 0 = if 0 = t then 1 else 0) ∧
      (∀ s t : Fin d, (E.change i j A hi hj).val s.succ t.succ =
        (V.change i j A hi hj).val s t))
    (hc : ∀ i j A hi hj, ∃ P : Fin k × Fin (d+1) → MvPolynomial (Fin k × Fin (d+1)) Γ(X, A),
      (∀ x, IsWeightedHomogeneous (fun y : Fin k × Fin (d+1) => W.w y.1) (P x) (W.w x.1)) ∧
      (∀ x e, e ∈ (P x).support → 2 ≤ e.degree) ∧
      (∀ M N : W.Mon (d+1) m, (F.change i j A hi hj).val M N =
        coeff (Finsupp.equivFunOnFinite.symm M.exp)
          (∏ x : Fin k × Fin (d+1),
            ((∑ l : Fin (d+1), C (((E.change i j A hi hj)⁻¹).val x.2 l) * MvPolynomial.X (x.1,l)) +
              P x) ^ N.exp x))) :
    ∀ i j A hi hj, (F.change i j A hi hj).det =
      (V.change i j A hi hj).det ^
        (-((∑ M : W.Mon (d+1) m, ∑ q : Fin k, M.exp (q,(0 : Fin (d+1))) : ℕ) : ℤ)) := by
  have h : F.det = V.det.power (-(W.exponent (d+1) m : ℤ)) := by
    apply W.directed_det E V m F
    · intro i j A hi hj
      exact ⟨(ha i j A hi hj).1,(ha i j A hi hj).2⟩
    · intro i j A hi hj
      obtain ⟨P, hw, ho, he⟩ := hc i j A hi hj
      refine ⟨⟨P, hw, ho⟩, ?_⟩
      ext M N
      rw [W.corrected_entry]
      exact he M N
  intro i j A hi hj
  change F.det.change i j A hi hj = _
  rw [h]
  rfl

#check @Radial.Lifts.adapted
#check @nonlinear_top
#check @directed_overlap_checked
#print axioms nonlinear_top
#print axioms directed_det
#print axioms directed_overlap_checked

end RationalCurves.Weights
