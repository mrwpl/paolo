import RationalCurves.VerticalDifferential
import RationalCurves.PointAtSeed
import RationalCurves.DirectionalReframing

/-! Ambient differentials applied to a section along the seed. -/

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

def component (j : Fin (d.N+1)) :
    Γ(extension d.equations i U,A) →ₗ[Γ(U.toScheme,A)] Γ(U.toScheme,A) :=
  have := isLocallyFree_omega_of_smooth (π₁ d.equations)
  have := Omega_isFiniteType (π₁ d.equations)
  probe (toFields d.equations i) (U.ι ≫ seed d.equations)
    (a.trans (Scheme.Hom.preimage_mono U.ι P.c.section_mem))
    (Tangent.d (π₁ d.equations) (P.w j))

def seedComponent (j : Fin (d.N+1)) := (U.ι.appLE _ _ a).hom (P.seedValues j)

theorem seedComponent_unit : IsUnit (P.seedComponent a P.l) :=
  (P.unit.map P.c.σ).map (U.ι.appLE _ _ a).hom

theorem component_basis (j : Fin (d.N+1)) (t : Fin (r+1)) :
    P.component a j ((P.c.seedFrame U.ι).basis A a t) =
      (U.ι.appLE _ _ a).hom (P.jacobian j t) := by
  have := isLocallyFree_omega_of_smooth (π₁ d.equations)
  have := Omega_isFiniteType (π₁ d.equations)
  exact P.c.frame_slope U.ι a (P.w j) t

theorem component_sum (j : Fin (d.N+1)) (z : Γ(extension d.equations i U,A)) :
    ∑ t, (U.ι.appLE _ _ a).hom (P.jacobian j t) *
      ((P.c.seedFrame U.ι).basis A a).repr z t = P.component a j z := by
  have H := congrArg (P.component a j) (((P.c.seedFrame U.ι).basis A a).sum_repr z)
  refine Eq.trans ?_ H
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [_root_.map_smul, smul_eq_mul, mul_comm, P.component_basis]

theorem component_axis :
    ∃ c : Γ(U.toScheme,A), ∀ j,
      P.component a j (sectionAxis d.equations i U A) = c * P.seedComponent a j := by
  have := isLocallyFree_omega_of_smooth (π₁ d.equations)
  have := Omega_isFiniteType (π₁ d.equations)
  obtain ⟨z,hz⟩ := P.speed_scalar
  let h := a.trans (Scheme.Hom.preimage_mono U.ι P.c.section_mem)
  let f := (U.ι ≫ seed d.equations).appLE _ _ h
  refine ⟨f.hom z, fun j => ?_⟩
  refine (sectionAxis_value d.equations i U h (P.w j)).trans ?_
  change f.hom (P.speedOn (P.w j)) = _
  rw [hz,map_mul]
  exact congrArg (f.hom z * ·) (ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE U.ι (seed d.equations) _ _ _ P.c.section_mem a) _).symm

end Data.Chart
end Cone
end
end RationalCurves
