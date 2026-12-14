import FanoThreefolds.DegreeOneMonicKernel
import StacksFrontier.RingTheory.GradedAlgebra.WeightedPresentation
import StacksFrontier.RingTheory.GradedAlgebra.LiftPresentation
open MvPolynomial Stacks.RingTheory.HomogeneousQuotient

noncomputable section

namespace FanoThreefolds.DegreeOnePreparation

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The actual homogeneous hypersurface quotient presents the target
algebra, and both directions of this isomorphism preserve every degree. -/
theorem exists_graded_equiv_of_monic_last (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (w : Fin 5 → ℕ) (I : HomogeneousIdeal (weightedHomogeneousSubmodule k w))
    (F Q : MvPolynomial (Fin 4) k) (hI : I.toIdeal = Ideal.span {X 4 ^ 2 - (rename Fin.castSucc F + rename Fin.castSucc Q * X 4)})
    (v : Fin 5 → A) (hv : ∀ i, v i ∈ 𝒜 (w i))
    (he : v 4 ^ 2 = aeval (fun i : Fin 4 => v i.castSucc) F +
      aeval (fun i : Fin 4 => v i.castSucc) Q * v 4)
    (hs : Function.Surjective (aeval v : MvPolynomial (Fin 5) k →ₐ[k] A))
    (hn : ∀ p q : MvPolynomial (Fin 4) k, aeval (fun i : Fin 4 => v i.castSucc) p +
      v 4 * aeval (fun i : Fin 4 => v i.castSucc) q = 0 → p=0 ∧ q=0) :
    ∃ e : (MvPolynomial (Fin 5) k ⧸ I.toIdeal) ≃ₐ[k] A,
      (∀ n b, b ∈ quotientGrading _ I n → e b ∈ 𝒜 n) ∧
      (∀ n a, a ∈ 𝒜 n → e.symm a ∈ quotientGrading _ I n) := by
  let f : MvPolynomial (Fin 5) k →ₐ[k] A := aeval v
  have hker : I.toIdeal ≤ RingHom.ker f.toRingHom := by
    rw [hI,Ideal.span_singleton_le_iff_mem]
    change aeval v (X 4 ^ 2 - (rename Fin.castSucc F + rename Fin.castSucc Q * X 4)) = 0
    simp [eval_rename_initial,he]
  let g := Ideal.Quotient.liftₐ I.toIdeal f fun p hp => hker hp
  have hg : Function.Surjective g := fun a => by
    obtain ⟨p,hp⟩ := hs a
    exact ⟨Ideal.Quotient.mk _ p,hp⟩
  have hi : Function.Injective g :=
    RingHom.lift_injective_of_ker_le_ideal I.toIdeal (fun _ hp => hker hp)
      (hI.symm ▸ ker_le_monic_last_general 4 F Q v he hn)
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

end FanoThreefolds.DegreeOnePreparation
