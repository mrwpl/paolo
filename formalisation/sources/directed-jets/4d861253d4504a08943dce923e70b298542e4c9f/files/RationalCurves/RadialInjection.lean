import RationalCurves.OrderedBlockMap
import RationalCurves.BlockFactor

/-! Under simultaneous alignment, the injection of the inverse
twist factors through a free bundle of rank k, one copy per weight. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace Block
variable {C Z : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k N : ℕ}
    (j : Z ⟶ (space L k (N+1)).left) (s : Fin (N+1) → Γ(base j,⊤))

abbrev constants (Z : Scheme.{u}) (k : ℕ) := fun _ : Fin k => 𝟙_ Z.Modules

def seed_map : ⨁ (constants Z k) ⟶ W j :=
  biproduct.lift (fun a : Index k (N+1) =>
    biproduct.π (constants Z k) a.1 ≫ homOfSection (summand j a) (seed j s a.1 a.2))

theorem factor_arrow (hs : Radial.Spans s) (hr : AllRadial j s) :
    ∃ f : dual (common j) ⟶ ⨁ constants Z k, Mono f ∧ f ≫ seed_map j s = inclusion j := by
  obtain ⟨t,ht⟩ := trivial_factor j s hs hr
  let f : dual (common j) ⟶ ⨁ constants Z k :=
    biproduct.lift (fun q => Arrows.scalar (common j) (t q))
  have e : f ≫ seed_map j s = inclusion j := by
    refine biproduct.hom_ext _ _ ?_
    rintro ⟨q,I⟩
    rw [Category.assoc,column]
    unfold seed_map
    rw [biproduct.lift_π,← Category.assoc]
    unfold f
    rw [biproduct.lift_π,ht,Arrows.product]
  have := injective j
  exact ⟨f,mono_of_mono_fac e,e⟩

end Block
end
end RationalCurves.Ambient
