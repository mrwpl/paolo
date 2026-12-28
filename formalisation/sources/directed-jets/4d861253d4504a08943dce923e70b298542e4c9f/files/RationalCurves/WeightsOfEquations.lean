import RationalCurves.RelativeJetIdeal
import RationalCurves.JetScale
import RationalCurves.WeightDetection

/-! Coefficients of G have the coefficient weight. Those of ω have
one extra unit of weight, from differentiating the arc. -/

open MvPolynomial
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 600000

variable {K D I A J R S : Type*} [Field K] [CommRing D] [Fintype I]
  [CommRing R] [CommRing S] {k e : ℕ}

theorem dilate_tuple (s : I → D) (ψ : Parameters k I D →+* R) (a : R) :
    push (dilate wt ψ a) (k+1) ∘ raw k s =
      scaleT a (k+1) ∘ push ψ (k+1) ∘ raw k s := by
  apply tuple_ext
  · intro j
    simp only [Function.comp_apply,zero_scale,zero_push,raw_zero,dilate_C]
  · intro j
    rw [block_push,block_raw,dilate_X,← block_raw s j, ← block_push]
    exact (term_scale a ((push ψ (k+1) ∘ raw k s) j.2) j.1.succ).symm

namespace Family
variable (F : Family K D I A J e)

theorem scalar_scale (α : D →+* R) (a : R) (n : ℕ) :
    (scaleT a n).comp (F.scalar α n) = F.scalar α n :=
  RingHom.ext fun _ => scale_const _ _

theorem values_scale (α : D →+* R) (a : R) (x : I → Trunc R (k+1)) (i : A) :
    F.values α (scaleT a (k+1) ∘ x) i = scaleT a (k+1) (F.values α x i) := by
  rw [values,values,map_eval₂Hom,F.scalar_scale]
  rfl

theorem forms_scale (α : D →+* R) (a : R) (x : I → Trunc R (k+1)) (j : J) :
    F.forms α (scaleT a (k+1) ∘ x) j =
      reduce k (Polynomial.C a) * scaleT a k (F.forms α x j) := by
  simp only [forms,EulerForm.value,map_sum,Finset.mul_sum,map_mul,map_eval₂Hom,F.scalar_scale,
    Function.comp_apply,scale_cut,speed_scale]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm]
  rfl

theorem value_weight (i : A) (m : Fin (k+1)) :
    IsWeightedHomogeneous wt (F.relation k (.inl (i,m))) m.val := by
  apply detect_weight
  have hc : (dilate wt Polynomial.C Polynomial.X).comp
      (C : D →+* Parameters k I D) = Polynomial.C.comp C :=
    RingHom.ext (dilate_C _ _ _)
  rw [relation,← term_push,F.values_push,hc,dilate_tuple,F.values_scale,
    term_scale,← F.values_push,term_push]

theorem form_weight (j : J) (m : Fin k) :
    IsWeightedHomogeneous wt (F.relation k (.inr (j,m))) (m.val+1) := by
  apply detect_weight
  have hc : (dilate wt Polynomial.C Polynomial.X).comp
      (C : D →+* Parameters k I D) = Polynomial.C.comp C :=
    RingHom.ext (dilate_C _ _ _)
  rw [relation,← term_push,F.forms_push,hc,dilate_tuple,F.forms_scale,
    term_const_mul,term_scale,← F.forms_push,term_push,pow_succ',mul_assoc]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem homogeneous (k : ℕ) :
    (F.ideal k).IsHomogeneous (weightedHomogeneousSubmodule D wt) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨(⟨a,n⟩|⟨j,n⟩),rfl⟩
  · exact ⟨n.val,F.value_weight a n⟩
  · exact ⟨n.val+1,F.form_weight j n⟩

end Family
end
end RationalCurves.Jets
