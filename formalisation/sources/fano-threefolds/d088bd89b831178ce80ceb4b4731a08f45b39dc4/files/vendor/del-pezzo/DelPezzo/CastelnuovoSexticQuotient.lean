import StacksFrontier.AlgebraicGeometry.HomogeneousQuotient.Basic
import StacksFrontier.RingTheory.GradedAlgebra.WeightedPresentation
import StacksFrontier.RingTheory.GradedAlgebra.LiftPresentation
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Quadratic normal division in the last of four weighted variables. -/

open MvPolynomial Stacks.RingTheory.HomogeneousQuotient

noncomputable section

namespace DelPezzo

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private def lastEquiv (k : Type*) [Field k] :
    MvPolynomial (Fin 4) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 3) k) :=
  (renameEquiv k (finRotate 4)).trans (finSuccEquiv k 3)

private theorem lastEquiv_three :
    lastEquiv k (X 3) = Polynomial.X := by
  change finSuccEquiv k 3 (rename (finRotate 4) (X (Fin.last 3))) = _
  rw [rename_X,finRotate_last,finSuccEquiv_X_zero]

private theorem lastEquiv_rename (F : MvPolynomial (Fin 3) k) :
    lastEquiv k (rename Fin.castSucc F) = Polynomial.C F := by
  have h : (lastEquiv k).toAlgHom.comp (rename Fin.castSucc) = Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change finSuccEquiv k 3 (rename (finRotate 4) (rename Fin.castSucc (X i))) = _
    rw [rename_X,rename_X,show finRotate 4 i.castSucc = i.succ from finRotate_of_lt i.isLt,
      finSuccEquiv_X_succ]
    rfl
  exact AlgHom.congr_fun h F

private theorem eval_rename_first (v : Fin 4 → A) (F : MvPolynomial (Fin 3) k) :
    aeval v (rename Fin.castSucc F) = aeval (fun i : Fin 3 => v i.castSucc) F := by
  have h : (aeval v : MvPolynomial (Fin 4) k →ₐ[k] A).comp (rename Fin.castSucc) =
      aeval (fun i : Fin 3 => v i.castSucc) := by ext i; simp
  exact AlgHom.congr_fun h F

/-- A quadratic relation monic in the fourth variable generates the entire
kernel if evaluation is injective on its two-term normal forms. -/
theorem ker_le_monic_last (F : MvPolynomial (Fin 3) k) (v : Fin 4 → A)
    (he : v 3 ^ 2 = aeval (fun i : Fin 3 => v i.castSucc) F)
    (hn : ∀ p q : MvPolynomial (Fin 3) k, aeval (fun i : Fin 3 => v i.castSucc) p +
      v 3 * aeval (fun i : Fin 3 => v i.castSucc) q = 0 → p=0 ∧ q=0) :
    RingHom.ker (aeval v : MvPolynomial (Fin 4) k →ₐ[k] A).toRingHom ≤
      Ideal.span {X 3 ^ 2 - rename Fin.castSucc F} := by
  let G : MvPolynomial (Fin 4) k := X 3 ^ 2 - rename Fin.castSucc F
  let E := lastEquiv k
  have hE : E G = Polynomial.X ^ 2 - Polynomial.C F := by
    simp [G,E,lastEquiv_three,lastEquiv_rename]
  have hmon : (E G).Monic := by rw [hE]; exact Polynomial.monic_X_pow_sub_C F (by decide)
  have hdeg : (E G).natDegree = 2 := by rw [hE,Polynomial.natDegree_X_pow_sub_C]
  have hG : aeval v G = 0 := by simp [G,eval_rename_first,he]
  intro p hp
  change aeval v p = 0 at hp
  let r := E p %ₘ E G
  have hd : r.natDegree ≤ 1 := by
    have h := Polynomial.natDegree_modByMonic_lt (E p) hmon
      (fun h => by rw [h,Polynomial.natDegree_one] at hdeg; omega)
    change (E p %ₘ E G).natDegree ≤ 1
    omega
  have hr : E.symm r = rename Fin.castSucc (r.coeff 0) + X 3 * rename Fin.castSucc (r.coeff 1) := by
    apply E.injective
    rw [E.apply_symm_apply,map_add,map_mul,lastEquiv_rename,lastEquiv_three,lastEquiv_rename]
    exact (Polynomial.eq_X_add_C_of_natDegree_le_one hd).trans (by ring)
  have hpr : p = E.symm r + G * E.symm (E p /ₘ E G) := by
    apply E.injective
    rw [map_add,map_mul,E.apply_symm_apply,E.apply_symm_apply]
    exact (Polynomial.modByMonic_add_div _ _).symm
  have hr0 : aeval v (E.symm r) = 0 := by
    rwa [hpr,map_add,map_mul,hG,zero_mul,add_zero] at hp
  rw [hr,map_add,map_mul,aeval_X,eval_rename_first,eval_rename_first] at hr0
  obtain ⟨hc₀,hc₁⟩ := hn _ _ hr0
  have hr' : E.symm r = 0 := by simp [hr,hc₀,hc₁]
  rw [hpr,hr',zero_add]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- The actual homogeneous hypersurface quotient presents the target
algebra, and both directions of this isomorphism preserve every degree. -/
theorem exists_graded_equiv_of_monic_last (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (w : Fin 4 → ℕ) (I : HomogeneousIdeal (weightedHomogeneousSubmodule k w))
    (F : MvPolynomial (Fin 3) k) (hI : I.toIdeal = Ideal.span {X 3 ^ 2 - rename Fin.castSucc F})
    (v : Fin 4 → A) (hv : ∀ i, v i ∈ 𝒜 (w i))
    (he : v 3 ^ 2 = aeval (fun i : Fin 3 => v i.castSucc) F)
    (hs : Function.Surjective (aeval v : MvPolynomial (Fin 4) k →ₐ[k] A))
    (hn : ∀ p q : MvPolynomial (Fin 3) k, aeval (fun i : Fin 3 => v i.castSucc) p +
      v 3 * aeval (fun i : Fin 3 => v i.castSucc) q = 0 → p=0 ∧ q=0) :
    ∃ e : (MvPolynomial (Fin 4) k ⧸ I.toIdeal) ≃ₐ[k] A,
      (∀ n b, b ∈ quotientGrading _ I n → e b ∈ 𝒜 n) ∧
      (∀ n a, a ∈ 𝒜 n → e.symm a ∈ quotientGrading _ I n) := by
  let f : MvPolynomial (Fin 4) k →ₐ[k] A := aeval v
  have hker : I.toIdeal ≤ RingHom.ker f.toRingHom := by
    rw [hI,Ideal.span_singleton_le_iff_mem]
    change aeval v (X 3 ^ 2 - rename Fin.castSucc F) = 0
    simp [eval_rename_first,he]
  let g := Ideal.Quotient.liftₐ I.toIdeal f fun p hp => hker hp
  have hg : Function.Surjective g := fun a => by
    obtain ⟨p,hp⟩ := hs a
    exact ⟨Ideal.Quotient.mk _ p,hp⟩
  have hi : Function.Injective g :=
    RingHom.lift_injective_of_ker_le_ideal I.toIdeal (fun _ hp => hker hp)
      (hI.symm ▸ ker_le_monic_last F v he hn)
  let e := AlgEquiv.ofBijective g ⟨hi,hg⟩
  have hgrade (n : ℕ) (b) (hb : b ∈ quotientGrading (weightedHomogeneousSubmodule k w) I n) :
      e b ∈ 𝒜 n := by
    obtain ⟨p,hp,rfl⟩ := (mem_quotientGrading_iff _ I).mp hb
    exact GradedAlgebra.aeval_mem_grading_of_isWeightedHomogeneous 𝒜 hv hp
  refine ⟨e,hgrade,?_⟩
  intro n a ha
  obtain ⟨b,hb,he⟩ := DirectSum.exists_mem_map_eq_of_surjective e.toAlgHom.toRingHom.toAddMonoidHom
    hgrade e.surjective ha
  change e b = a at he
  rwa [← he,e.symm_apply_apply]

end DelPezzo
