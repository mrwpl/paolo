import RationalCurves.BigOnIntegralSupports
import MiyaokaMori.AlgebraicGeometry.Morphisms.ProjectiveOverField
import MiyaokaMori.AlgebraicGeometry.Cohomology.Coherent.Stacks01ys
import MiyaokaMori.AlgebraicGeometry.Cohomology.Coherent.ClosedSubschemeProjectiveSpaceCohomologyFinite
import MiyaokaMori.AlgebraicGeometry.Cohomology.Coherent.SheafCohomologyFiniteTwoOutOfThree

/-! Compute h⁰ over the specified ground field. Prove finiteness via an
embedding so that no finiteness assumption is needed on the test curve. -/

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

def count (F : X.Modules) : ℤ := Module.finrank K (sheafCohomology X F 0)

theorem count_nonnegative (F : X.Modules) : 0 ≤ count K F := Int.natCast_nonneg _

theorem finite (hp : IsProjectiveOver K X) (F : X.Modules) [F.IsCoherent] :
    Module.Finite K (sheafCohomology X F 0) := by
  obtain ⟨n,j,hj,hk⟩ := hp
  have : IsLocallyNoetherian (ProjectiveSpace n K) :=
    LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace n K ↘ Spec (CommRingCat.of K))
  have : ((Scheme.Modules.pushforward j).obj F).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite j F
  have := finiteDimensional_sheafCohomology_projectiveSpace n ((Scheme.Modules.pushforward j).obj F) 0
  exact finite_sheafCohomology_of_finite_pushforward_of_isClosedImmersion j F 0

theorem count_pos (hp : IsProjectiveOver K X) (F : X.Modules) [F.IsCoherent] :
    0 < count K F ↔ ∃ s : Γ(F,⊤), s ≠ 0 := by
  have := finite K hp F
  unfold count
  rw [Int.natCast_pos]
  refine ⟨exists_section_ne_zero_of_finrank_pos F,?_⟩
  rintro ⟨s,hs⟩
  have : Nontrivial (sheafCohomology X F 0) := by
    have e := sheafCohomologyZeroEquiv F
    exact ⟨e.symm s,0,fun h => hs (e.symm.map_eq_zero_iff.mp h)⟩
  exact Module.finrank_pos

theorem count_le (hp : IsProjectiveOver K X) {F G : X.Modules} [G.IsCoherent]
    (i : F ⟶ G) [Mono i] : count K F ≤ count K G := by
  have := finite K hp G
  exact Int.ofNat_le.mpr (LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (sheafCohomology.mapOver K i 0) from
      sheafCohomology.map_zero_injective_of_mono i))

theorem count_iso {F G : X.Modules} (e : F ≅ G) : count K F = count K G :=
  congrArg (Nat.cast : ℕ → ℤ) (sheafCohomology.finrank_eq_of_iso K e 0)

end
end RationalCurves.Positivity
