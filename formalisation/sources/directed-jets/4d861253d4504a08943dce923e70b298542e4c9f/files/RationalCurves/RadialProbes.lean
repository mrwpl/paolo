import RationalCurves.VerticalComponent
import RationalCurves.ConeBlockChanges

/-! Two expressions for the vertical multiplier on overlaps. The
Jacobian comparison transports every section of the pulled lift. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

namespace Data.Chart
variable {d} (P : d.Chart n r)


open EtaleChart.Coordinates
variable {U : X.Opens} {A : U.toScheme.Opens}
  (a : A ≤ U.ι ⁻¹ᵁ P.c.base) [Smooth (π₁ d.equations)]

variable (Q : d.Chart n r) (b : A ≤ U.ι ⁻¹ᵁ Q.c.base)

theorem seedComponent_change (j : Fin (d.N+1)) :
    Q.seedComponent b j = P.factor Q U.ι a b * P.seedComponent a j := by
  have h : A ≤ U.ι ⁻¹ᵁ (P.c.base ⊓ Q.c.base) := le_inf a b
  have e := congrArg (U.ι.appLE _ A h).hom
    (P.seed_change Q inf_le_left inf_le_right j)
  rw [map_mul,toSmaller,toSmaller] at e
  exact e

theorem component_change (j : Fin (d.N+1)) (z : Γ(extension d.equations i U,A)) :
    Q.component b j z = P.factor Q U.ι a b * P.component a j z := by
  have h : A ≤ U.ι ⁻¹ᵁ (P.c.base ⊓ Q.c.base) := le_inf a b
  let L := (P.c.seedFrame U.ι).basis A a
  suffices Q.component b j = P.factor Q U.ι a b • P.component a j by
    rw [this,LinearMap.smul_apply,smul_eq_mul]
  apply L.ext
  intro v
  rw [LinearMap.smul_apply,smul_eq_mul,← Q.component_sum b j]
  unfold L
  rw [P.component_basis]
  exact P.jacobian_change Q inf_le_left inf_le_right U.ι h j v

variable {B : U.toScheme.Opens} (h : B ≤ A)
theorem seedComponent_res (j : Fin (d.N+1)) :
    restriction h (P.seedComponent a j) = P.seedComponent (h.trans a) j :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_map U.ι a (homOfLE h).op) _

theorem component_axis_res (j : Fin (d.N+1)) :
    restriction h (P.component a j (sectionAxis d.equations i U A)) =
      P.component (h.trans a) j (sectionAxis d.equations i U B) := by
  have := isLocallyFree_omega_of_smooth (π₁ d.equations)
  have := Omega_isFiniteType (π₁ d.equations)
  unfold component
  rw [sectionAxis_value,sectionAxis_value]
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (U.ι ≫ seed d.equations)
    (a.trans (Scheme.Hom.preimage_mono U.ι P.c.section_mem)) (homOfLE h).op) _

end Data.Chart
end Cone
end
end RationalCurves
