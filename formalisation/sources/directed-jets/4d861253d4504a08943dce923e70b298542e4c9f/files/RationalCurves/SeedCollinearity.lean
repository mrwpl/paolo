import RationalCurves.RadialProbes

/-! The proportionality factor is canonical on the seed, unchanged
by line frames, and compatible with every restriction. -/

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

def multiplier : Γ(U.toScheme,A) := (P.component_axis a).choose

theorem axis_formula (j : Fin (d.N+1)) :
    P.component a j (sectionAxis d.equations i U A) =
      P.multiplier a * P.seedComponent a j :=
  (P.component_axis a).choose_spec j

theorem multiplier_unique {c : Γ(U.toScheme,A)}
    (h : ∀ j, P.component a j (sectionAxis d.equations i U A) = c * P.seedComponent a j) :
    c = P.multiplier a :=
  (P.seedComponent_unit a).mul_right_cancel ((h _).symm.trans (P.axis_formula a _))

theorem multiplier_res {B : U.toScheme.Opens} (h : B ≤ A) :
    restriction h (P.multiplier a) = P.multiplier (h.trans a) := by
  apply P.multiplier_unique
  intro j
  rw [← P.component_axis_res a h j,P.axis_formula,map_mul,P.seedComponent_res]

theorem multiplier_eq (Q : d.Chart n r) (b : A ≤ U.ι ⁻¹ᵁ Q.c.base) :
    P.multiplier a = Q.multiplier b := by
  apply Q.multiplier_unique b
  intro j
  rw [P.component_change a Q b j, P.axis_formula, P.seedComponent_change a Q b j, mul_left_comm]

end Data.Chart
end Cone
end
end RationalCurves
