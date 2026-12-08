import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.KrullDimension.BaseChange

noncomputable section

open scoped TensorProduct

namespace FanoThreefolds.PanelE

universe u v w

variable {E : Type u} [Field E] (K : Type v) [Field K] [Algebra E K]
  {A : Type w} [CommRing A] [Algebra E A]

/-- The K-point on the scalar extension of an affine chart induced by the supplied E-point. -/
def pointBase_chartPoint (x : A →ₐ[E] E) : A ⊗[E] K →ₐ[E] K :=
  (Algebra.TensorProduct.lid E K).toAlgHom.comp
    (Algebra.TensorProduct.map x (AlgHom.id E K))

theorem pointBase_chartPoint_tmul (x : A →ₐ[E] E) (a : A) (c : K) :
    pointBase_chartPoint K x (a ⊗ₜ[E] c) = x a • c := by
  simp [pointBase_chartPoint]

theorem pointBase_chartPoint_ker (x : A →ₐ[E] E) :
    RingHom.ker (pointBase_chartPoint K x) =
      (RingHom.ker x).map (algebraMap A (A ⊗[E] K)) := by
  have surj : Function.Surjective x :=
    fun a => ⟨algebraMap E A a, x.commutes a⟩
  let t := Algebra.TensorProduct.map x (AlgHom.id E K)
  let e := Algebra.TensorProduct.lid E K
  have h : RingHom.ker (pointBase_chartPoint K x) = RingHom.ker t := by
    ext z
    change e (t z) = 0 ↔ t z = 0
    exact ⟨fun hz => e.injective (hz.trans e.map_zero.symm), fun hz => hz ▸ e.map_zero⟩
  exact h.trans (Algebra.TensorProduct.rTensor_ker (C := K) x surj)

/-- Membership in *every* power of the marked ideal is preserved and reflected.
The two fields and the affine algebra may live in distinct universes. -/
theorem pointBase_chartPoint_pow_iff (x : A →ₐ[E] E) (a : A) (n : ℕ) :
    algebraMap A (A ⊗[E] K) a ∈ RingHom.ker (pointBase_chartPoint K x) ^ n ↔
      a ∈ RingHom.ker x ^ n := by
  rw [pointBase_chartPoint_ker, ← Ideal.map_pow]
  change a ∈ (((RingHom.ker x ^ n).map (algebraMap A (A ⊗[E] K))).comap
    (algebraMap A (A ⊗[E] K))) ↔ _
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat]

/-- Powers of the maximal ideal of a closed point can be tested before taking its stalk. -/
theorem pointBase_local_order_iff {R : Type*} [CommRing R] (p : Ideal R) [p.IsMaximal]
    (a : R) (n : ℕ) :
    algebraMap R (Localization.AtPrime p) a ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ n ↔ a ∈ p ^ n := by
  change a ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ n).under R ↔ _
  rw [IsLocalization.AtPrime.under_maximalIdeal_pow p (Localization.AtPrime p) n]

theorem pointBase_chartPoint_stalkPow_iff (x : A →ₐ[E] E) (a : A) (n : ℕ) :
    let p := RingHom.ker x
    let q := RingHom.ker (pointBase_chartPoint K x)
    letI : p.IsMaximal := RingHom.ker_isMaximal_of_surjective x
      (fun c => ⟨algebraMap E A c, x.commutes c⟩)
    letI : q.IsMaximal := RingHom.ker_isMaximal_of_surjective (pointBase_chartPoint K x)
      (fun c => ⟨(1 : A) ⊗ₜ[E] c, by simp [pointBase_chartPoint_tmul]⟩)
    algebraMap (A ⊗[E] K) (Localization.AtPrime q) (algebraMap A (A ⊗[E] K) a) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ n ↔
      algebraMap A (Localization.AtPrime p) a ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ n := by
  letI : (RingHom.ker x).IsMaximal := RingHom.ker_isMaximal_of_surjective x
    (fun a => ⟨algebraMap E A a, x.commutes a⟩)
  letI : (RingHom.ker (pointBase_chartPoint K x)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c =>
      ⟨(1 : A) ⊗ₜ[E] c, by simp [pointBase_chartPoint_tmul]⟩
  dsimp only
  rw [pointBase_local_order_iff, pointBase_local_order_iff]
  exact pointBase_chartPoint_pow_iff K x a n

/-- The quotient by the extended ideal of a complete base on the chart has the same
Krull dimension, with no reducedness or purity hypothesis on the base ideal. -/
theorem pointBase_chart_base_dimension [Algebra.FiniteType E A] (I : Ideal A) :
    ringKrullDim (A ⧸ I) =
      ringKrullDim ((A ⊗[E] K) ⧸ (I.map (algebraMap A (A ⊗[E] K)))) := by
  let e := Algebra.TensorProduct.quotientTensorEquiv (R := E) E K A I
  let c := Algebra.TensorProduct.comm E K (A ⧸ I)
  letI := Algebra.TensorProduct.rightAlgebra (R := E) (A := K) (B := A ⧸ I)
  exact (Algebra.IsPushout.ringKrullDim_eq E K (A ⧸ I) (K ⊗[E] (A ⧸ I))).trans
    (ringKrullDim_eq_of_ringEquiv (c.toRingEquiv.trans e.toRingEquiv))

end FanoThreefolds.PanelE
