import RationalCurves.PullRadialVector
import RationalCurves.SeedChartTest

/-! Projective ratios are constant in the vertical direction. The
Leibniz rule gives a single multiplier on all ambient coordinates. -/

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

abbrev speedOn := Projective.velocity
  ((toFields d.equations i).app P.c.domain (axis d.equations i P.c.domain))

theorem speed_ratio (j : Fin (d.N+1)) :
    P.speedOn (Projective.coordRing (π₂ d.equations ≫ d.e.emb)
      P.above P.standard (Projective.ratio K P.l j)) = 0 := by
  let x := restriction P.standard (Projective.ratio K P.l j)
  have e := Scheme.Hom.appLE_comp_appLE (π₂ d.equations) d.e.emb
    P.ambient (d.e.emb ⁻¹ᵁ P.ambient) P.c.domain le_rfl P.above
  have ee := ConcreteCategory.congr_hom e x
  exact (congrArg P.speedOn ee.symm).trans
    (annihilate d.equations i P.above ((d.e.emb.appLE _ _ le_rfl).hom x))

theorem speed_scalar :
    ∃ c : Γ(punctured d.equations,P.c.domain), ∀ j, P.speedOn (P.w j) = c * P.w j := by
  obtain ⟨c,h⟩ := (show P.w P.l ∣ P.speedOn (P.w P.l) from P.unit.dvd)
  refine ⟨c,fun j => ?_⟩
  have e := (scale_tuple d.equations P.trivialize P.above P.standard).2 j
  change P.w j = P.w P.l * _ at e
  rw [e]
  have e' : P.speedOn (P.w P.l * _) = _ := Projective.velocity_mul
    ((toFields d.equations i).app P.c.domain (axis d.equations i P.c.domain)) (P.w P.l)
    (Projective.coordRing (π₂ d.equations ≫ d.e.emb) P.above P.standard (Projective.ratio K P.l j))
  have hx := P.speed_ratio j
  unfold speedOn at hx h
  rw [e', hx, mul_zero, zero_add, h]
  ring

end Data.Chart
end Cone
end
end RationalCurves
