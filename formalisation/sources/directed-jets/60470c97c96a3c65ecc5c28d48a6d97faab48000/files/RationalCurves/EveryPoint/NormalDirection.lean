import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Normal and tangential vector fields at the generic point of a
component. The residue field need not be the ground field. The
conormal injection detects the chosen local equation, and projectivity
lifts both tests to the surface local ring. -/

open KaehlerDifferential
open scoped TensorProduct
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K R L : Type u} [Field K] [CommRing R] [Field L]
    [Algebra K R] [Algebra K L] [Algebra R L] [IsScalarTower K R L]
    [Algebra.FormallySmooth K R] (hq : Function.Surjective (algebraMap R L))

include hq in
theorem lift_cotangent_test (z : Ω[R⁄K] →ₗ[R] L) :
    ∃ d : Derivation K R R, ∀ x, algebraMap R L (d x) = z (D K R x) := by
  obtain ⟨a,ha⟩ := Module.projective_lifting_property (Algebra.linearMap R L) z hq
  exact ⟨a.compDer (D K R), fun x => DFunLike.congr_fun ha (D K R x)⟩

include hq in
theorem lift_residue_tangent (d : Derivation K L L) :
    ∃ t : Derivation K R R, ∀ x, algebraMap R L (t x) = d (algebraMap R L x) := by
  obtain ⟨t,ht⟩ := lift_cotangent_test hq (d.compAlgebraMap R).liftKaehlerDifferential
  refine ⟨t,fun x => ?_⟩
  rw [ht,Derivation.liftKaehlerDifferential_comp_D]
  rfl

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem cotangent_uniformizer {v : R} (hv : Irreducible v) :
    v ∉ IsLocalRing.maximalIdeal R ^ 2 := by
  rw [hv.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  rintro ⟨x,h⟩
  rw [pow_two,mul_assoc] at h
  exact hv.not_isUnit (isUnit_of_dvd_one ⟨x,mul_left_cancel₀ hv.ne_zero
    ((mul_one v).trans h)⟩)

include hq in
theorem normal_vector [Algebra.FormallySmooth K L] {v : R} (hv : Irreducible v) :
    ∃ n : Derivation K R R, algebraMap R L (n v) ≠ 0 := by
  let I := RingHom.ker (algebraMap R L)
  have hi : I = IsLocalRing.maximalIdeal R := IsLocalRing.ker_eq_maximalIdeal _ hq
  have h : v ∈ I := by rw [hi,hv.maximalIdeal_eq]; exact Ideal.subset_span (by simp)
  let w := I.toCotangent ⟨v,h⟩
  have hw : w ≠ 0 := by
    unfold w
    rw [ne_eq, Ideal.toCotangent_eq_zero]
    change v ∉ I ^ 2
    rw [hi]
    exact cotangent_uniformizer hv
  have hin : Function.Injective (kerCotangentToTensor K R L) := by
    obtain ⟨a,ha⟩ := (Algebra.FormallySmooth.iff_split_injection (R := K) hq).mp inferInstance
    have h' : Function.LeftInverse a (kerCotangentToTensor K R L) :=
      fun x => DFunLike.congr_fun ha x
    exact h'.injective
  have hn : (1 : L) ⊗ₜ[R] D K R v ≠ 0 :=
    fun e => hw (hin (show kerCotangentToTensor K R L w = _ from e.trans (map_zero _).symm))
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero L hn
  let z := (f.restrictScalars R).comp (TensorProduct.mk R L Ω[R⁄K] 1)
  obtain ⟨n,h⟩ := lift_cotangent_test hq z
  exact ⟨n,fun he => hf ((h v).symm.trans he)⟩

end
end RationalCurves.EveryPoint
