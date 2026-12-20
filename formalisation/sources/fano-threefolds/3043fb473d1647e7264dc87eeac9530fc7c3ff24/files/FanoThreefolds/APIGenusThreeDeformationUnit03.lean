import FanoThreefolds.APIGenusThreeDeformationUnit02
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.AlgebraicGeometry.PullbackCarrier

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TensorProduct HomogeneousIdeal Graded
open Stacks.RingTheory.HomogeneousQuotient

universe u
namespace FanoThreefolds.PanelE.API20261208.WeightedPair
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

section Change
variable {R : Type u} [CommRing R] (F : WeightedPair R) (S : Type u) [CommRing S] [Algebra R S]

private abbrev extended := F.map (algebraMap R S)

private theorem extended_ideal : (extended F S).ideal.toIdeal =
    Ideal.map (MvPolynomial.algebraTensorAlgEquiv R S)
      (Ideal.map (Algebra.TensorProduct.includeRight : MvPolynomial (Fin 6) R →ₐ[R] _)
        F.ideal.toIdeal) := by
  change Ideal.span {_, _} = Ideal.map _ (Ideal.map _ (Ideal.span {F.quadric.val, F.quartic.val}))
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, Ideal.map_span,
    Set.image_insert_eq, Set.image_singleton]
  have coeff (p : MvPolynomial (Fin 6) R) : MvPolynomial.algebraTensorAlgEquiv R S ((1 : S) ⊗ₜ[R] p) =
      MvPolynomial.map (algebraMap R S) p := by rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  change Ideal.span {_, _} = Ideal.span {MvPolynomial.algebraTensorAlgEquiv R S ((1 : S) ⊗ₜ[R] F.quadric.val),
    MvPolynomial.algebraTensorAlgEquiv R S ((1 : S) ⊗ₜ[R] F.quartic.val)}
  rw [coeff, coeff]
  rfl

private def extendEquiv : S ⊗[R] F.coordinateRing ≃ₐ[S] (extended F S).coordinateRing :=
  (Algebra.TensorProduct.tensorQuotientEquiv S _ S F.ideal.toIdeal).trans
    (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv R S) (extended_ideal F S))

private theorem extend_tmul (s : S) (p : MvPolynomial (Fin 6) R) :
    extendEquiv F S (s ⊗ₜ[R] Ideal.Quotient.mk F.ideal.toIdeal p) =
      Ideal.Quotient.mk (extended F S).ideal.toIdeal (C s * MvPolynomial.map (algebraMap R S) p) := by
  change Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv R S) (extended_ideal F S)
    (Algebra.TensorProduct.tensorQuotientEquiv S (MvPolynomial (Fin 6) R) S F.ideal.toIdeal
      (s ⊗ₜ[R] Ideal.Quotient.mk F.ideal.toIdeal p)) = _
  rw [Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
  change Ideal.Quotient.mk _ (MvPolynomial.algebraTensorAlgEquiv R S (s ⊗ₜ[R] p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, smul_eq_C_mul]

private def extendHom : Stacks.ProjBaseChange.grading F.grading S →+*ᵍ (extended F S).grading where
  __ := (extendEquiv F S).toRingEquiv.toRingHom
  map_mem := by
    intro i x hx
    have hx' : x ∈ Submodule.span S ((F.grading i).map ((TensorProduct.mk R S _) 1)) := by
      rw [← Submodule.baseChange_eq_span]; exact hx
    refine Submodule.span_induction (p := fun x _ => extendEquiv F S x ∈ (extended F S).grading i)
      ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (mem_quotientGrading_iff _ _).mp hb
      change extendEquiv F S (1 ⊗ₜ[R] Ideal.Quotient.mk _ p) ∈ _
      rw [extend_tmul, map_one, one_mul]
      apply quotientGrading_mk_mem
      intro d hd
      exact hp (fun hz => hd (by rw [coeff_map, hz, map_zero]))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

private def extendInv : (extended F S).grading →+*ᵍ Stacks.ProjBaseChange.grading F.grading S where
  __ := (extendEquiv F S).symm.toRingEquiv.toRingHom
  map_mem := by
    classical
    intro i b hb
    obtain ⟨p, hp, rfl⟩ := (mem_quotientGrading_iff _ _).mp hb
    let z : S ⊗[R] F.coordinateRing := ∑ d ∈ p.support,
      p.coeff d ⊗ₜ[R] Ideal.Quotient.mk F.ideal.toIdeal (monomial d 1)
    have hz : extendEquiv F S z = Ideal.Quotient.mk _ p := by
      simp only [z, map_sum, extend_tmul, MvPolynomial.map_monomial, map_one, C_mul_monomial, mul_one]
      rw [← map_sum, p.support_sum_monomial_coeff]
    change (extendEquiv F S).symm (Ideal.Quotient.mk _ p) ∈ _
    rw [← hz, AlgEquiv.symm_apply_apply]
    apply Submodule.sum_mem
    intro d hd
    apply Submodule.tmul_mem_baseChange_of_mem
    apply quotientGrading_mk_mem
    exact isWeightedHomogeneous_monomial _ _ _ (hp (MvPolynomial.mem_support_iff.mp hd))

/-- The quotient by the coefficientwise image of the equation represents the base change of its Proj. -/
theorem exists_cartesian_map : ∃ j : (extended F S).model ⟶ F.model,
    IsPullback j (extended F S).toSpec F.toSpec (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let e := extendHom F S
  let e' := extendInv F S
  have le : e'.comp e = GradedRingHom.id _ := GradedRingHom.ext fun x => (extendEquiv F S).symm_apply_apply x
  have re : e.comp e' = GradedRingHom.id _ := GradedRingHom.ext fun x => (extendEquiv F S).apply_symm_apply x
  have he := Stacks.ProjectiveCohomology.irrelevant_le_map_of_gradedRightInverse e e' re
  have he' := Stacks.ProjectiveCohomology.irrelevant_le_map_of_gradedRightInverse e' e le
  have hf := irrelevant_le_map_comp (Stacks.ProjBaseChange.irrelevant_le_map F.grading S) he
  refine ⟨Proj.map (e.comp (Stacks.ProjBaseChange.includeRight F.grading S)) hf, ?_⟩
  have sq := Stacks.ProjBaseChange.isPullback_map_of_baseChange F.grading S hf he he' le re rfl
  have hscalar : CommRingCat.ofHom (algebraMap S ↥(Stacks.ProjBaseChange.grading F.grading S 0)) ≫
        CommRingCat.ofHom e.gradedZeroRingHom = CommRingCat.ofHom (algebraMap S ↥((extended F S).grading 0)) := by
    rw [← CommRingCat.ofHom_comp]
    congr 1
    exact RingHom.ext fun s => Subtype.ext ((extendEquiv F S).commutes s)
  rw [Proj.map_toSpecZero_assoc, ← Spec.map_comp, hscalar] at sq
  exact sq

end Change

/-- Cartesian specialization of the two equations at any scalar. -/
theorem pencil_fibre {k : Type u} [Field k] (W : WeightedPair k) (a : k) :
    ∃ j : (W.move a).model ⟶ W.pencil.model,
      IsPullback j (W.move a).toSpec W.pencil.toSpec (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) := by
  letI : Algebra (Polynomial k) k := (Polynomial.evalRingHom a).toAlgebra
  have sq := W.pencil.exists_cartesian_map k
  let cartesian (P : WeightedPair k) : Prop := ∃ j : P.model ⟶ W.pencil.model,
    IsPullback j P.toSpec W.pencil.toSpec (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)))
  exact (congrArg cartesian (W.specialize_pencil a)).mp sq

end
end FanoThreefolds.PanelE.API20261208.WeightedPair
