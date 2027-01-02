import RationalCurves.RationalDerivation

/-! An intrinsic direction of the function field is detected by
the functions on any affine open. -/
namespace RationalCurves.Extension
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem detect (A : Type*) [CommRing A] [IsDomain A] [Algebra A F] [IsFractionRing A F]
    (D : Derivation K F F) {x : F} (hx : D x = 1) :
    ∃ a : A, D (algebraMap A F a) ≠ 0 := by
  by_contra! he
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (A := A) x
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
  have h : x * algebraMap A F b = algebraMap A F a := by
    rw [← e,div_mul_cancel₀ _ hn]
  have h' := congrArg D h
  rw [D.leibniz,hx,he b,he a,smul_zero,zero_add,smul_eq_mul,mul_one] at h'
  exact hn h'

end RationalCurves.Extension
