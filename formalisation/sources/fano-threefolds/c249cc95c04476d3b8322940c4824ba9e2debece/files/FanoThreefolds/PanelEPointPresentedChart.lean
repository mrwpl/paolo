import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

noncomputable section

open scoped TensorProduct

namespace FanoThreefolds.PanelE

universe u v

/-- Base extension of a finite polynomial presentation, over fields in independent
universes, yields the quotient by the coefficientwise images of the same equations. -/
noncomputable def pointBase_presentedChartEquiv {E : Type u} (K : Type v)
    [Field E] [Field K] [Algebra E K] {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) E) :
    K ⊗[E] ((MvPolynomial (Fin n) E) ⧸ Ideal.span (Set.range F)) ≃ₐ[K]
      (MvPolynomial (Fin n) K) ⧸
        Ideal.span (Set.range (fun j => MvPolynomial.map (algebraMap E K) (F j))) := by
  let P := MvPolynomial (Fin n) E
  let P' := MvPolynomial (Fin n) K
  let I : Ideal P := Ideal.span (Set.range F)
  let i : P →ₐ[E] K ⊗[E] P := Algebra.TensorProduct.includeRight
  let e : K ⊗[E] P ≃ₐ[K] P' := MvPolynomial.algebraTensorAlgEquiv E K
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := E) K P K I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change Ideal.span _ = (I.map i.toRingHom).map e.toRingHom
  rw [Ideal.map_map,show I = Ideal.span (Set.range F) from rfl,Ideal.map_span]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨F j,⟨j,rfl⟩,?_⟩
    change MvPolynomial.algebraTensorAlgEquiv E K ((1 : K) ⊗ₜ[E] F j) = _
    simp only [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    refine ⟨j,?_⟩
    change _ = MvPolynomial.algebraTensorAlgEquiv E K ((1 : K) ⊗ₜ[E] F j)
    simp only [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

theorem pointBase_presentedChartEquiv_tmul_mk {E : Type u} (K : Type v)
    [Field E] [Field K] [Algebra E K] {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) E)
    (c : K) (p : MvPolynomial (Fin n) E) :
    pointBase_presentedChartEquiv K F (c ⊗ₜ[E] Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (c • MvPolynomial.map (algebraMap E K) p) := by
  change Ideal.Quotient.mk _ (MvPolynomial.algebraTensorAlgEquiv E K (c ⊗ₜ[E] p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]

end FanoThreefolds.PanelE
