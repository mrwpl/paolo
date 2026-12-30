import RationalCurves.ParameterDerivation
import RationalCurves.ExtendFieldDerivation

/-! Descend the normalized polynomial tests by the faithful inclusion
of the function field of the reduced image. -/
open Polynomial
namespace RationalCurves.Extension
noncomputable section
variable {K L I : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
  [Fintype I] {e : ℕ}

theorem descend_test (g : L →+* RatFunc K)
    (hg : ∀ a : K, g (algebraMap K L a) = algebraMap K (RatFunc K) a)
    (hn : ∃ y : L, ∀ a : K, g y ≠ algebraMap K (RatFunc K) a)
    (D : Derivation K L L) (ω : EulerForm K I e) (P : I → K[X]) (h : Jets.pfaff ω P = 0)
    (w : I → L) (c : RatFunc K) (hc : c ≠ 0)
    (hw : ∀ i, algebraMap K[X] (RatFunc K) (P i) = c * g (w i)) :
    ω.value (algebraMap K L) w (fun i => D (w i)) = 0 := by
  letI : Algebra L (RatFunc K) := g.toAlgebra
  haveI : IsScalarTower K L (RatFunc K) := IsScalarTower.of_algebraMap_eq fun a => (hg a).symm
  obtain ⟨δ,hδ⟩ := lift_parameter hn D
  have hz := cancel_scale ω P δ h (g ∘ w) c hc hw
  apply g.injective
  have ht : g.comp (algebraMap K L) = algebraMap K (RatFunc K) := RingHom.ext hg
  have he (a : L) : g (D a) = δ (g a) := (hδ a).symm
  simp only [EulerForm.value, map_sum, map_mul, MvPolynomial.map_eval₂Hom, ht, he, map_zero]
  exact hz
end
end RationalCurves.Extension
