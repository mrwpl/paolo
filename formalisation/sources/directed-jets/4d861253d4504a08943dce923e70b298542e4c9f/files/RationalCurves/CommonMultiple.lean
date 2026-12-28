import RationalCurves.HeightOneDenominator
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! A pair of vectors on a common generic line admits a primitive
relation. In a finite free module each coordinate is then divisible
by the denominator. -/

universe u v w
namespace RationalCurves.Primitive
noncomputable section
set_option maxHeartbeats 550000

variable {A : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  {E : Type v} [AddCommGroup E] [Module A E]
  {K : Type w} [Field K] [Algebra A K] [IsFractionRing A K]
  {F : Type*} [AddCommGroup F] [Module K F]

theorem relation (p : E →ₛₗ[algebraMap A K] F) (hp : Function.Injective p)
    {x y : E} (w : K) (h : w • p x = p y) :
    ∃ a b : A, a ≠ 0 ∧ IsRelPrime a b ∧ a • y = b • x := by
  obtain ⟨s,t,ht,e⟩ := IsFractionRing.div_surjective (A := A) w
  have ht0 := nonZeroDivisors.ne_zero ht
  obtain ⟨a,b,c,hab,hca,hcb⟩ := UniqueFactorizationMonoid.exists_reduced_factors t ht0 s
  have hc : c ≠ 0 := by rintro rfl; exact ht0 (by rw [← hca,zero_mul])
  have ha : a ≠ 0 := by rintro rfl; exact ht0 (by rw [← hca,mul_zero])
  have hi := IsFractionRing.injective A K
  have e' : algebraMap A K a * w = algebraMap A K b := by
    apply mul_left_cancel₀ ((map_ne_zero_iff _ hi).mpr hc)
    rw [← mul_assoc,← map_mul,← map_mul,hca,hcb,mul_comm,← e,div_mul_cancel₀ _ ((map_ne_zero_iff _ hi).mpr ht0)]
  refine ⟨a,b,ha,hab,hp ?_⟩
  rw [map_smulₛₗ,map_smulₛₗ,← h,smul_smul,e']

theorem divisible [Module.Free A E] [Module.Finite A E]
    {x y : E} {a b : A} (hab : IsRelPrime a b) (he : a • y = b • x) :
    ∃ z : E, a • z = x := by
  classical
  let e := Module.Free.chooseBasis A E
  have h (j) : a ∣ e.equivFun x j := by
    apply hab.dvd_of_dvd_mul_left
    refine ⟨e.equivFun y j,?_⟩
    exact congrArg (fun t => t j) ((map_smul e.equivFun b x).symm.trans
      ((congrArg e.equivFun he.symm).trans (map_smul e.equivFun a y)))
  choose q hq using h
  refine ⟨e.equivFun.symm q, e.equivFun.injective ?_⟩
  rw [map_smul,LinearEquiv.apply_symm_apply]
  exact funext fun j => (hq j).symm

end
end RationalCurves.Primitive
