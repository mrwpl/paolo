import FanoThreefolds.LowGenusSmoothChartAlgebra
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Projection

attribute [local instance] MvPolynomial.gradedAlgebra

section Rescale

variable {R : Type u} [CommRing R] {σ : Type v} [SetLike σ R] [AddSubgroupClass σ R]
  (G : ℕ → σ) [GradedRing G] {L : Type*} [Field L] (f : R →+* L) (t : L)

/-- Rescale the cone by a scalar in a field containing its generic point. -/
private noncomputable def rescale : R →+* L :=
  (DirectSum.toSemiring (fun d => (AddMonoidHom.mulRight (t ^ d)).comp
      (f.toAddMonoidHom.comp (AddSubmonoidClass.subtype (G d))))
    (by simp)
    (fun {i j} a b => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, AddSubmonoidClass.coe_subtype,
        SetLike.coe_gMul, map_mul, pow_add]
      ring)).comp (DirectSum.decomposeRingEquiv G).toRingHom

private theorem rescale_apply {d : ℕ} {a : R} (ha : a ∈ G d) :
    rescale G f t a = f a * t ^ d := by
  rw [rescale,RingHom.comp_apply]
  have eq : (DirectSum.decomposeRingEquiv G).toRingHom a =
      DirectSum.of (fun i => G i) d ⟨a,ha⟩ := DirectSum.decompose_of_mem G ha
  rw [eq,DirectSum.toSemiring_of]
  rfl

/-- Normalize at a degree-one coordinate. Every homogeneous equation on
the resulting prime chart belongs to the given cone ideal and conversely. -/
theorem prime_chart (p : Ideal R) [hp : p.IsPrime] (hom : p.IsHomogeneous G)
    (x : R) (hx : x ∈ G 1) (nz : x ∉ p) :
    ∃ r ∈ (p ⊔ Ideal.span {x - 1}).minimalPrimes,
      ∀ (d : ℕ) (a : R), a ∈ G d → (a ∈ r ↔ a ∈ p) := by
  classical
  let K := FractionRing (R ⧸ p)
  let v : R →+* K := (algebraMap (R ⧸ p) K).comp (Ideal.Quotient.mk p)
  have vanish (a : R) : v a = 0 ↔ a ∈ p := by
    change algebraMap (R ⧸ p) K (Ideal.Quotient.mk p a) = 0 ↔ _
    rw [← map_zero (algebraMap (R ⧸ p) K)]
    exact (IsFractionRing.injective (R ⧸ p) K).eq_iff.trans Ideal.Quotient.eq_zero_iff_mem
  have nonzero : v x ≠ 0 := mt (vanish x).mp nz
  let g := rescale G v (v x)⁻¹
  let J := RingHom.ker g
  letI : J.IsPrime := RingHom.ker_isPrime g
  have keep {d : ℕ} {a : R} (ha : a ∈ G d) : a ∈ J ↔ a ∈ p := by
    change rescale G v (v x)⁻¹ a = 0 ↔ _
    rw [rescale_apply G v _ ha,mul_eq_zero,or_iff_left (pow_ne_zero _ (inv_ne_zero nonzero))]
    exact vanish a
  have inc : p ≤ J := by
    intro a ha
    rw [← DirectSum.sum_support_decompose G a]
    exact Ideal.sum_mem J fun j _ =>
      (keep (DirectSum.decompose G a j).property).mpr (hom j ha)
  have unit : x - 1 ∈ J := by
    change g (x - 1) = 0
    rw [map_sub,map_one]
    change rescale G v (v x)⁻¹ x - 1 = 0
    rw [rescale_apply G v _ hx,pow_one,mul_inv_cancel₀ nonzero,sub_self]
  obtain ⟨r,minimal,below⟩ := Ideal.exists_minimalPrimes_le
    (sup_le inc ((Ideal.span_singleton_le_iff_mem J).mpr unit))
  exact ⟨r,minimal,fun _ _ ha =>
    ⟨fun h => (keep ha).mp (below h),fun h => (le_sup_left.trans minimal.le) h⟩⟩

end Rescale

/-- A component of the normalized chart loses at most one dimension from
the cone. This uses the principal ideal theorem in the cone quotient. -/
theorem chart_dimension_lower {k : Type u} [Field k] {m c d : ℕ}
    (p r : Ideal (MvPolynomial (Fin m) k)) [p.IsPrime]
    {z : MvPolynomial (Fin m) k} (minimal : r ∈ (p ⊔ Ideal.span {z}).minimalPrimes)
    (cap : p.height ≤ (c : ℕ∞))
    (dim : ringKrullDim (MvPolynomial (Fin m) k ⧸ r) = (d : WithBot ℕ∞)) :
    m ≤ c + (1 + d) := by
  let S := MvPolynomial (Fin m) k
  let Q := r.map (Ideal.Quotient.mk p)
  have inc : p ≤ r := le_sup_left.trans minimal.le
  letI : r.IsPrime := minimal.isPrime
  letI : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    ((Ideal.mk_ker (I := p)).trans_le inc)
  have hQ : Q.height ≤ 1 := Ideal.map_height_le_one_of_mem_minimalPrimes minimal
  have e : ringKrullDim ((S ⧸ p) ⧸ Q) = (d : WithBot ℕ∞) :=
    (ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE inc)).trans dim
  have eq := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient k S p
  have dimS : ringKrullDim S = (m : WithBot ℕ∞) := by
    rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial k (Fin m),Nat.card_fin]
  rw [dimS,Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient
    k (S ⧸ p) Q,e] at eq
  have num : (m : ℕ∞) = p.height + (Q.height + (d : ℕ∞)) := WithBot.coe_injective eq
  have bound := num.le.trans (add_le_add cap (add_le_add hQ le_rfl))
  exact_mod_cast bound

end FanoThreefolds.PanelE.GenusBound.Projection
