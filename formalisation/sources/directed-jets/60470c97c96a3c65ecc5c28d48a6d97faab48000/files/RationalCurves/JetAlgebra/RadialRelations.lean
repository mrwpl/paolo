import RationalCurves.JetAlgebra.RadialAlgebra
import RationalCurves.RelativeJetIdeal
import RationalCurves.JetScale

/-! Homogeneous cone equations impose no additional equations on the radial
polynomial quotient. The equations here are the actual coefficients of
the universal truncated tuple, not their radicals. -/

open MvPolynomial
open RationalCurves.Jets
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {R ι : Type*} [CommRing R] {k b : ℕ}

def radialScalar (R : Type*) [CommRing R] (k b : ℕ) :
    Trunc (MvPolynomial (Fin b) R) (k+1) :=
  push (radialEval k b (fun _ : Unit => (1 : R))) (k+1)
    (raw k (fun _ : Unit => (1 : R)) ())

theorem radialScalar_center : atZero k (radialScalar R k b) = 1 := by
  rw [radialScalar,zero_push,raw_zero]
  simp [radialEval]

theorem radialScalar_block (q : Fin k) :
    term (radialScalar R k b) q.succ =
      if h : q.val < b then X ⟨q.val,h⟩ else 0 := by
  rw [radialScalar,term_push]
  change radialEval k b (fun _ : Unit => (1 : R))
    (block (raw k (fun _ : Unit => (1 : R))) (q,())) = _
  rw [block_raw]
  simp [radialEval]

theorem radial_raw (s : ι → R) :
    push (radialEval k b s) (k+1) ∘ raw k s =
      fun i => reduce (k+1) (Polynomial.C (C (s i))) * radialScalar R k b := by
  apply tuple_ext
  · intro i
    rw [Function.comp_apply,zero_push,raw_zero,map_mul,atZero_reduce,
      Polynomial.coeff_C_zero,radialScalar_center,mul_one]
    simp [radialEval]
  · rintro ⟨q,i⟩
    rw [block_push,block_raw]
    change radialEval k b s (X (q,i)) =
      term (reduce (k+1) (Polynomial.C (C (s i))) * radialScalar R k b) q.succ
    rw [term_const_mul,radialScalar_block]
    by_cases h : q.val < b <;> simp [radialEval,h]

variable {K A : Type*} [Field K] [Fintype ι] {e : ℕ}
  (F : Jets.Family K R ι A Empty e)

/-- Radial substitution kills every actual jet relation of a homogeneous
cone whose section satisfies the equations. -/
theorem cone_relations_le_radial_kernel
    (hhom : ∀ a, ∃ n, (F.G a).IsHomogeneous n)
    (hseed : ∀ a, eval₂Hom F.κ F.s (F.G a) = 0) :
    F.ideal k ≤ RingHom.ker (radialEval k b F.s) := by
  rw [F.vanishing]
  have hbase : (radialEval k b F.s).comp C = C := by
    ext a
    simp [radialEval]
  rw [hbase]
  refine ⟨fun i => ?_,fun a => ?_,fun j => isEmptyElim j⟩
  · rw [Function.comp_apply,zero_push,raw_zero]
    simp [radialEval]
  · obtain ⟨n,hn⟩ := hhom a
    rw [Jets.Family.values,radial_raw]
    have he : (fun i => reduce (k+1) (Polynomial.C (C (F.s i))) * radialScalar R k b) =
        (fun i => radialScalar R k b * reduce (k+1) (Polynomial.C (C (F.s i)))) := by
      funext i
      exact mul_comm _ _
    rw [he,EulerForm.homogeneous_over _ hn]
    have hv : eval₂Hom (F.scalar (C : R →+* MvPolynomial (Fin b) R) (k+1))
        (fun i => reduce (k+1) (Polynomial.C (C (F.s i)))) (F.G a) = 0 := by
      have h := congrArg
        (((reduce (k+1)).comp Polynomial.C).comp (C : R →+* MvPolynomial (Fin b) R))
        (hseed a)
      simpa only [RingHom.comp_apply,MvPolynomial.map_eval₂Hom,map_zero,
        Jets.Family.scalar,RingHom.comp_assoc] using h
    rw [hv,mul_zero]

theorem cone_relations_le_high_radial (hbk : b ≤ k) (j : ι) (u : R)
    (hu : u * F.s j = 1) (hhom : ∀ a, ∃ n, (F.G a).IsHomogeneous n)
    (hseed : ∀ a, eval₂Hom F.κ F.s (F.G a) = 0) :
    F.ideal k ≤ highIdeal (R := R) (ι := ι) k b ⊔ radialIdeal k b F.s := by
  rw [← radial_kernel F.s hbk j u hu]
  exact cone_relations_le_radial_kernel F hhom hseed

/-- This is the quotient of the actual jet algebra by the images of I and J,
not just a quotient of its ambient polynomial algebra. -/
def coneRadialQuotient (hbk : b ≤ k) (j : ι) (u : R) (hu : u * F.s j = 1)
    (hhom : ∀ a, ∃ n, (F.G a).IsHomogeneous n)
    (hseed : ∀ a, eval₂Hom F.κ F.s (F.G a) = 0) :
    ((Parameters k ι R ⧸ F.ideal k) ⧸
      ((highIdeal (R := R) (ι := ι) k b).map (Ideal.Quotient.mk (F.ideal k)) ⊔
        (radialIdeal k b F.s).map (Ideal.Quotient.mk (F.ideal k)))) ≃ₐ[R]
      MvPolynomial (Fin b) R :=
  { ((Ideal.quotEquivOfEq (Ideal.map_sup _ _ _).symm).trans
      (DoubleQuot.quotQuotEquivQuotSup (F.ideal k)
        (highIdeal (R := R) (ι := ι) k b ⊔ radialIdeal k b F.s))).trans
        ((Ideal.quotEquivOfEq (sup_eq_right.mpr
          (cone_relations_le_high_radial F hbk j u hu hhom hseed))).trans
          (radialQuotient F.s hbk j u hu).toRingEquiv) with
    commutes' a := by
      change radialEval k b F.s (C a) = C a
      simp [radialEval] }

theorem coneRadialQuotient_mk (hbk : b ≤ k) (j : ι) (u : R) (hu : u * F.s j = 1)
    (hhom : ∀ a, ∃ n, (F.G a).IsHomogeneous n)
    (hseed : ∀ a, eval₂Hom F.κ F.s (F.G a) = 0) (p : Parameters k ι R) :
    coneRadialQuotient F hbk j u hu hhom hseed
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p)) = radialEval k b F.s p := rfl

end
end RationalCurves.JetAlgebra
