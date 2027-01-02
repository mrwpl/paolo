import RationalCurves.SpecializeFiniteType
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Obtain a finite coefficient field without choosing a root of a
weighted coordinate. Adjoin the entries and the inverse of the surviving
minor. A closed point of this finite type algebra preserves nonvanishing. -/

open MvPolynomial
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F E D : Type u} [Field F] [Field E] [CommRing D] {I : Type} [Finite I]

theorem finite_character (ρ : F →+* E) (a : D →+* F) (χ : MvPolynomial I D →+* E)
    (hc : ∀ r, χ (C r) = ρ (a r)) (w : MvPolynomial I D) (hw : χ w ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (ι : F →+* L) (β : MvPolynomial I D →+* L),
      ι.Finite ∧ β.comp C = ι.comp a ∧ RingHom.ker χ ≤ RingHom.ker β ∧ β w ≠ 0 := by
  letI := ρ.toAlgebra
  let t : Set E := Set.range (fun i : I => χ (X i)) ∪ {(χ w)⁻¹}
  have ht : t.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  let S := Algebra.adjoin F t
  have hmem (p : MvPolynomial I D) : χ p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C r => rw [hc]; exact S.algebraMap_mem (a r)
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact S.mul_mem hp (Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩))
  let φ := χ.codRestrict S.toSubring hmem
  letI : Algebra.FiniteType F S := .adjoin_of_finite ht
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (S : Type u)
  letI : Field (S ⧸ m) := Ideal.Quotient.field m
  letI : Module.Finite F (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (S ⧸ m)
  let π : S →ₐ[F] S ⧸ m := Ideal.Quotient.mkₐ F m
  let β := π.toRingHom.comp φ
  refine ⟨S ⧸ m,inferInstance,algebraMap F _,β,?_,?_,?_,?_⟩
  · rw [RingHom.finite_algebraMap]
    infer_instance
  · apply RingHom.ext
    intro r
    have he : φ (C r) = algebraMap F S (a r) := Subtype.ext (hc r)
    exact (congrArg π he).trans (π.commutes _)
  · intro p hp
    have he : φ p = 0 := Subtype.ext (RingHom.mem_ker.mp hp)
    exact RingHom.mem_ker.mpr ((congrArg π he).trans (map_zero π))
  · let b : S := ⟨(χ w)⁻¹,Algebra.subset_adjoin (Or.inr rfl)⟩
    have he : φ w * b = 1 := Subtype.ext (mul_inv_cancel₀ hw)
    exact ((IsUnit.of_mul_eq_one _ he).map π).ne_zero

end
end RationalCurves.EveryPoint
