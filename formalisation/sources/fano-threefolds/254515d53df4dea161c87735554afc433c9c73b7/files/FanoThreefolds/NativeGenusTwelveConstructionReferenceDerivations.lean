import FanoThreefolds.NativeGenusTwelveConstructionReferenceIntegral
import FanoThreefolds.NativeGenusTwelveConstructionReferenceJacobian

open MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

/-- Transfer a derivation through a commutative square of ring equivalences. -/
def transferDerivation {K L A B : Type u} [CommRing K] [CommRing L]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
    (b : K ≃+* L) (e : B ≃+* A) (comm : ∀ t, e (algebraMap L B (b t)) = algebraMap K A t)
    (D : Derivation K A A) : Derivation L B B where
  toFun x := e.symm (D (e x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' t x := by
    obtain ⟨a,rfl⟩ := b.surjective t
    apply e.injective
    change e (e.symm (D (e (b a • x)))) = e (b a • e.symm (D (e x)))
    simp only [Algebra.smul_def,map_mul,comm,RingEquiv.apply_symm_apply]
    simpa only [Algebra.smul_def] using D.map_smul a (e x)
  map_one_eq_zero' := by
    change e.symm (D (e 1)) = 0
    rw [map_one e,D.map_one_eq_zero,map_zero e.symm]
  leibniz' x y := by
    apply e.injective
    change e (e.symm (D (e (x * y)))) = e (x • e.symm (D (e y)) + y • e.symm (D (e x)))
    simp only [RingEquiv.apply_symm_apply,smul_eq_mul,map_add,map_mul,D.leibniz]

variable (k : Type u) [Field k]

def pivotDelta : QRing k := delta (qX k 0) (qX k 1) (qX k 2)

def tangent (i : Fin 3) : Derivation k (QPoly k) (QPoly k) :=
  pderiv (ULift.up (0 : Fin 4)) (qEquation k 0) • pderiv (ULift.up i.succ) -
    pderiv (ULift.up i.succ) (qEquation k 0) • pderiv (ULift.up (0 : Fin 4))

theorem tangent_eq_zero (i : Fin 3) : tangent k i (qEquation k 0) = 0 := by
  simp only [tangent,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]
  exact sub_eq_zero.mpr (mul_comm _ _)

theorem tangent_preserves (i : Fin 3) (x : QPoly k)
    (hx : Ideal.Quotient.mkₐ k (qIdeal k) x = 0) :
    Ideal.Quotient.mkₐ k (qIdeal k) (tangent k i x) = 0 := by
  change Ideal.Quotient.mk (qIdeal k) x = 0 at hx
  change Ideal.Quotient.mk (qIdeal k) _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,qIdeal_eq,Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨t,rfl⟩ := hx
  rw [Derivation.leibniz,tangent_eq_zero,smul_zero,add_zero,smul_eq_mul]
  exact dvd_mul_right _ _

def tangentQuotient (i : Fin 3) : Derivation k (QRing k) (QRing k) :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective k (qIdeal k))
    (d := tangent k i) (tangent_preserves k i)

theorem tangentQuotient_coord (i j : Fin 3) :
    tangentQuotient k j (qX k i.succ) = if i = j then pivotDelta k else 0 := by
  have val : tangentQuotient k j (qX k i.succ) =
      Ideal.Quotient.mk (qIdeal k) (tangent k j (qVar k i.succ)) :=
    Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective k (qIdeal k))
      (d := tangent k j) (tangent_preserves k j) (qVar k i.succ)
  have hz : pderiv (ULift.up (0 : Fin 4)) (qVar k i.succ) = 0 :=
    pderiv_X_of_ne (fun eq => Fin.succ_ne_zero i (congrArg ULift.down eq))
  rw [val,tangent,Derivation.sub_apply,Derivation.smul_apply,Derivation.smul_apply,
    q_deriv_u,hz,smul_zero,sub_zero,smul_eq_mul]
  by_cases h : i = j
  · subst j
    have hd : pderiv (ULift.up i.succ) (qVar k i.succ) = 1 := pderiv_X_self _
    rw [if_pos rfl,hd,mul_one]
    simp [pivotDelta,delta,qX,qVar,map_ofNat]
  · have hd : pderiv (ULift.up j.succ) (qVar k i.succ) = 0 :=
      pderiv_X_of_ne (fun eq => h (Fin.succ_injective _ (congrArg ULift.down eq)))
    rw [if_neg h,hd,mul_zero,map_zero]

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
