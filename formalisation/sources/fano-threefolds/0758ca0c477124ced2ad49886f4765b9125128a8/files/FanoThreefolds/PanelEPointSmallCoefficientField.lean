import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Basic.Countable.Small
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import StacksFrontier.NumberTheory.Padics.ComplexEmbeddingExtension

noncomputable section

namespace FanoThreefolds.PanelE

universe u v

/-- A single field in universe zero carries a finite system of actual polynomials
and marked coordinates, with honest embeddings into both the given field and ℂ. -/
theorem pointBase_exists_small_field_of_equations
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) (x : Fin n → k) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : IsAlgClosed E) (_ : Countable E)
      (i : E →+* k) (_ : E →+* ℂ) (F₀ : Fin m → MvPolynomial (Fin n) E)
      (x₀ : Fin n → E),
      (∀ j, MvPolynomial.map i (F₀ j) = F j) ∧ ∀ j, i (x₀ j) = x j := by
  classical
  let T : Finset k := (Finset.univ.biUnion (fun j => (F j).coeffs)) ∪ Finset.univ.image x
  let M := Subfield.closure (T : Set k)
  letI : Countable M := Cardinal.mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max (T : Set k)).trans
      (max_le (Cardinal.mk_le_aleph0_iff.mpr T.countable_toSet.to_subtype) le_rfl)
  let B := Shrink.{0} M
  let e : B ≃+* M := Shrink.ringEquiv.{0, u} M
  letI : CharZero B := charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
  letI : Countable B := Countable.of_equiv M e.symm.toEquiv
  let inc : B →+* k := M.subtype.comp e.toRingHom
  letI : Algebra B k := inc.toAlgebra
  let E := AlgebraicClosure B
  letI : Countable E := Cardinal.mk_le_aleph0_iff.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max B E).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl)
  let i : E →ₐ[B] k := IsAlgClosed.lift
  have hℂ : Cardinal.aleph0 < Cardinal.mk ℂ :=
    Cardinal.aleph0_lt_continuum.trans_eq Cardinal.mk_complex.symm
  obtain ⟨iℂ, _⟩ := Stacks.LAdic.exists_ringHom_comp_algebraMap_eq_of_countable
    (R := ℚ) (K := E) (L := ℂ)
    (algebraMap ℚ E).injective (algebraMap ℚ ℂ).injective
    (Cardinal.mk_le_aleph0.trans hℂ.le) hℂ
  have lifts {a : k} (ha : a ∈ T) : a ∈ Set.range i.toRingHom := by
    let v : M := ⟨a, Subfield.subset_closure ha⟩
    refine ⟨algebraMap B E (e.symm v), ?_⟩
    change i (algebraMap B E (e.symm v)) = a
    rw [i.commutes]
    change ((e (e.symm v) : M) : k) = a
    rw [e.apply_symm_apply] <;> rfl
  have hF (j : Fin m) : F j ∈ Set.range (MvPolynomial.map i.toRingHom) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact lifts (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩))
  have hx (j : Fin n) : x j ∈ Set.range i.toRingHom :=
    lifts (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  choose F₀ hF₀ using hF
  choose x₀ hx₀ using hx
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    i.toRingHom, iℂ, F₀, x₀, hF₀, hx₀⟩

/-- Homogeneous equations keep their degrees in either direction under embeddings,
even between fields in different universes. -/
theorem pointBase_map_homogeneous_iff {k : Type u} {K : Type v}
    [Field k] [Field K] {σ : Type*} (i : k →+* K) (f : MvPolynomial σ k) (n : ℕ) :
    (MvPolynomial.map i f).IsHomogeneous n ↔ f.IsHomogeneous n := by
  refine ⟨fun h d hd => h (d := d) ?_, fun h => h.map i⟩
  rw [MvPolynomial.coeff_map]
  exact fun hz => hd (i.injective (hz.trans i.map_zero.symm))

/-- Vanishing at a fixed tuple is preserved and reflected, including across universes. -/
theorem pointBase_map_eval_zero_iff {k : Type u} {K : Type v}
    [Field k] [Field K] {σ : Type*} (i : k →+* K) (x : σ → k) (f : MvPolynomial σ k) :
    MvPolynomial.eval (i ∘ x) (MvPolynomial.map i f) = 0 ↔ MvPolynomial.eval x f = 0 := by
  rw [← MvPolynomial.map_eval i]
  exact ⟨fun h => i.injective (h.trans i.map_zero.symm), fun h => h ▸ i.map_zero⟩

end FanoThreefolds.PanelE
