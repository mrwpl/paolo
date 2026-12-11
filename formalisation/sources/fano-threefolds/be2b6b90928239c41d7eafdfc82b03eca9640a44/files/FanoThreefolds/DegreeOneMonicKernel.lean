import StacksFrontier.AlgebraicGeometry.HomogeneousQuotient.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Logic.Equiv.Fin.Rotate

open MvPolynomial

namespace FanoThreefolds.DegreeOnePreparation

noncomputable section

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

private def lastVariableEquiv (n : ℕ) :
    MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  (renameEquiv k (finRotate (n+1))).trans (finSuccEquiv k n)

private theorem lastVariableEquiv_last (n : ℕ) :
    lastVariableEquiv (k := k) n (X (Fin.last n)) = Polynomial.X := by
  change finSuccEquiv k n (rename (finRotate (n+1)) (X (Fin.last n))) = _
  rw [rename_X,finRotate_last,finSuccEquiv_X_zero]

private theorem lastVariableEquiv_rename (n : ℕ) (F : MvPolynomial (Fin n) k) :
    lastVariableEquiv (k := k) n (rename Fin.castSucc F) = Polynomial.C F := by
  have h : (lastVariableEquiv (k := k) n).toAlgHom.comp (rename Fin.castSucc) =
      Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change finSuccEquiv k n (rename (finRotate (n+1)) (rename Fin.castSucc (X i))) = _
    rw [rename_X,rename_X,show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt,
      finSuccEquiv_X_succ]
    rfl
  exact AlgHom.congr_fun h F

theorem eval_rename_initial {n : ℕ} (v : Fin (n+1) → A)
    (F : MvPolynomial (Fin n) k) :
    aeval v (rename Fin.castSucc F) = aeval (fun i : Fin n => v i.castSucc) F := by
  have h : (aeval v : MvPolynomial (Fin (n+1)) k →ₐ[k] A).comp (rename Fin.castSucc) =
      aeval (fun i : Fin n => v i.castSucc) := by ext i; simp
  exact AlgHom.congr_fun h F

/-- General-arity monic quadratic division identifies the entire evaluation kernel
from actual normal-form independence. The reverse containment is immediate from `he`. -/
theorem ker_le_monic_last_general (n : ℕ) (F Q : MvPolynomial (Fin n) k)
    (v : Fin (n+1) → A)
    (he : v (Fin.last n) ^ 2 = aeval (fun i : Fin n => v i.castSucc) F +
      aeval (fun i : Fin n => v i.castSucc) Q * v (Fin.last n))
    (hn : ∀ p q : MvPolynomial (Fin n) k,
      aeval (fun i : Fin n => v i.castSucc) p +
        v (Fin.last n) * aeval (fun i : Fin n => v i.castSucc) q = 0 → p=0 ∧ q=0) :
    RingHom.ker (aeval v : MvPolynomial (Fin (n+1)) k →ₐ[k] A).toRingHom ≤
      Ideal.span {X (Fin.last n) ^ 2 - (rename Fin.castSucc F + rename Fin.castSucc Q * X (Fin.last n))} := by
  let G : MvPolynomial (Fin (n+1)) k := X (Fin.last n) ^ 2 - (rename Fin.castSucc F + rename Fin.castSucc Q * X (Fin.last n))
  let E := lastVariableEquiv (k := k) n
  have hE : E G = Polynomial.X ^ 2 - (Polynomial.C F + Polynomial.C Q * Polynomial.X) := by
    simp [G,E,lastVariableEquiv_last,lastVariableEquiv_rename]
  have hlt : (Polynomial.C F + Polynomial.C Q * Polynomial.X).natDegree <
      (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin n) k)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    apply lt_of_le_of_lt (Polynomial.natDegree_add_le ..)
    apply max_lt
    · simp
    · exact (Polynomial.natDegree_C_mul_le ..).trans_lt (by simp)
  have hmon : (E G).Monic := by
    rw [hE]
    exact (Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree hlt)
  have hdeg : (E G).natDegree = 2 := by
    rw [hE, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hG : aeval v G = 0 := by simp [G,eval_rename_initial,he]
  intro p hp
  change aeval v p = 0 at hp
  let r := E p %ₘ E G
  have hd : r.natDegree ≤ 1 := by
    have h := Polynomial.natDegree_modByMonic_lt (E p) hmon
      (fun h => by rw [h,Polynomial.natDegree_one] at hdeg; omega)
    change (E p %ₘ E G).natDegree ≤ 1
    omega
  have hr : E.symm r = rename Fin.castSucc (r.coeff 0) +
      X (Fin.last n) * rename Fin.castSucc (r.coeff 1) := by
    apply E.injective
    rw [E.apply_symm_apply,map_add,map_mul,lastVariableEquiv_rename,
      lastVariableEquiv_last,lastVariableEquiv_rename]
    exact (Polynomial.eq_X_add_C_of_natDegree_le_one hd).trans (by ring)
  have hpr : p = E.symm r + G * E.symm (E p /ₘ E G) := by
    apply E.injective
    rw [map_add,map_mul,E.apply_symm_apply,E.apply_symm_apply]
    exact (Polynomial.modByMonic_add_div _ _).symm
  have hr0 : aeval v (E.symm r) = 0 := by
    rwa [hpr,map_add,map_mul,hG,zero_mul,add_zero] at hp
  rw [hr,map_add,map_mul,aeval_X,eval_rename_initial,eval_rename_initial] at hr0
  obtain ⟨hc₀,hc₁⟩ := hn _ _ hr0
  have hr' : E.symm r = 0 := by simp [hr,hc₀,hc₁]
  rw [hpr,hr',zero_add]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

end
end FanoThreefolds.DegreeOnePreparation
