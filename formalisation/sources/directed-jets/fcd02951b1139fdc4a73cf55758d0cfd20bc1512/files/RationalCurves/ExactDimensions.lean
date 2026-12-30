import RationalCurves.DimensionsOfSections

/-! A restriction costs at most as many sections as its target has.
It costs exactly that many after the first cohomology vanishes. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open scoped AlgebraicGeometry
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]

variable (hp : IsProjectiveOver K X) {S : ShortComplex X.Modules}
    [S.X₂.IsCoherent] (hS : S.ShortExact)

include hp hS in
theorem count_range :
    count K S.X₂ = count K S.X₁ +
      (Module.finrank K (LinearMap.range (sheafCohomology.mapOver K S.g 0)) : ℤ) := by
  have := finite K hp S.X₂
  have := hS.mono_f
  have hi : Function.Injective (sheafCohomology.mapOver K S.f 0) :=
    sheafCohomology.map_zero_injective_of_mono S.f
  have he := (sheafCohomology.mapOver K S.g 0).finrank_range_add_finrank_ker
  rw [← sheafCohomology.range_mapOver_f_eq_ker_mapOver_g hS K 0,
    LinearMap.finrank_range_of_inj hi,add_comm] at he
  unfold count
  exact_mod_cast he.symm

include hp hS in
theorem count_bound [S.X₃.IsCoherent] :
    count K S.X₂ ≤ count K S.X₁ + count K S.X₃ := by
  rw [count_range K hp hS]
  have := finite K hp S.X₃
  exact add_le_add_right (Int.ofNat_le.mpr (Submodule.finrank_le _)) _

include hp hS in
theorem count_add (ha : Acyclic S.X₁) :
    count K S.X₂ = count K S.X₁ + count K S.X₃ := by
  have : Subsingleton (sheafCohomology X S.X₁ 1) := ha 1 one_pos
  have surj : Function.Surjective (sheafCohomology.mapOver K S.g 0) :=
    sheafCohomology.map_g_surjective_of_subsingleton hS 0 1 rfl
  rw [count_range K hp hS,LinearMap.range_eq_top.mpr surj,finrank_top]
  rfl

end
end RationalCurves.Positivity
