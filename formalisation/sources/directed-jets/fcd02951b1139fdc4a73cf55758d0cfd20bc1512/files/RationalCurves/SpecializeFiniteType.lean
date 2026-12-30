import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Choose a closed point in a nonempty principal open of the
affine cone over a homogeneous prime. The algebra map of the
original field is fixed throughout. -/

universe u
namespace RationalCurves.Specialize
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200

variable {K B : Type u} [Field K] [IsAlgClosed K] [CommRing B]

theorem avoid (ι : K →+* B) (hι : ι.FiniteType)
    (p : Ideal B) [hp : p.IsPrime] (w : B) (hw : w ∉ p) :
    ∃ β : B →+* K, β.comp ι = RingHom.id K ∧ p ≤ RingHom.ker β ∧ β w ≠ 0 := by
  letI := ι.toAlgebra
  letI : Algebra.FiniteType K B := hι
  letI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  obtain ⟨m,hm,hpm,hwm⟩ : ∃ m : Ideal B, m.IsMaximal ∧ p ≤ m ∧ w ∉ m := by
    by_contra! h
    apply hw
    rw [← hp.radical,p.radical_eq_jacobson]
    exact Ideal.mem_sInf.mpr fun m hm => h m hm.2 hm.1
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  let ψ : (B ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  let β := ψ.comp (Ideal.Quotient.mkₐ K m)
  refine ⟨β.toRingHom, RingHom.ext (fun a => β.commutes a),fun b hb => ?_,?_⟩
  · change ψ (Ideal.Quotient.mk m b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hpm hb),map_zero]
  · intro e
    exact hwm (Ideal.Quotient.eq_zero_iff_mem.mp
      (ψ.injective (e.trans (map_zero ψ).symm)))

end
end RationalCurves.Specialize
