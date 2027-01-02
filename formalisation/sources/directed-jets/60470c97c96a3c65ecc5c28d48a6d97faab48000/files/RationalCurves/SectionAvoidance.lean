import RationalCurves.StalkDetection
import RationalCurves.MultiplyByFrame

/-! A basepoint-free twist cannot decrease the dimension of sections.
We need injectivity on global sections only, so finite detection avoids
any restrictions on associated points of the supporting scheme. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable (K : Type u) [Field K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable (F H : X.Modules) [F.IsCoherent] [H.IsLineBundle]

theorem count_free [Infinite K] (hp : IsProjectiveOver K X) (hf : Free H) :
    count K F ≤ count K (Scheme.Modules.tensor F H) := by
  obtain ⟨s,hs⟩ := detect K F hp
  obtain ⟨t,ht⟩ := avoid K H hf s
  let f := multiply F t
  have := coherent_twist H F
  have := finite K hp (Scheme.Modules.tensor F H)
  refine Int.ofNat_le.mpr (LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (sheafCohomology.mapOver K f 0) from ?_))
  refine (injective_iff_map_eq_zero _).mpr fun v hv => hs v fun x hx => ?_
  have he : f.app ⊤ (sheafCohomologyZeroEquiv F v) = 0 := by
    rw [← sheafCohomologyZeroEquiv_naturality]
    change sheafCohomologyZeroEquiv _ (sheafCohomology.mapOver K f 0 v) = _
    rw [hv,map_zero]
  have inj : Function.Injective (moduleStalkMap X x f) := (multiply_bijective F t x (ht x hx)).1
  apply inj
  rw [moduleStalkMap_germ,he,map_zero,map_zero]

theorem count_inverse [Infinite K] (hp : IsProjectiveOver K X) (hf : Free H) :
    count K (Scheme.Modules.tensor F (dual H)) ≤ count K F := by
  have := coherent_twist (dual H) F
  let e : Scheme.Modules.tensor (Scheme.Modules.tensor F (dual H)) H ≅ F :=
    tensorAssocIso _ _ _ ≪≫ tensorCongrRightIso F
      (commute _ _ ≪≫ Classical.choice (SheafOfModules.IsLineBundle.tensor_dual_iso H)) ≪≫ tensorUnitIso F
  exact (count_free K _ H hp hf).trans_eq (count_iso K e)

end
end RationalCurves.Positivity
