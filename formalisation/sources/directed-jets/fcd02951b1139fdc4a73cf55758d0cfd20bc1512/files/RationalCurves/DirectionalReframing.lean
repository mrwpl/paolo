import RationalCurves.LinearCoefficients
import RationalCurves.SeedReframing
import RationalCurves.FirstVariation

/-! The matrix of the ambient linear terms changes by the seed-frame
matrix on the source and the line-frame scalar on the target. -/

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


variable (Q : d.Chart n r) {B : X.Opens}
  (a : B ≤ P.c.base) (b : B ≤ Q.c.base)
  {Y : Scheme.{u}} (l : Y ⟶ X) {A : Y.Opens} (h : A ≤ l ⁻¹ᵁ B)

theorem base_constant {W : (punctured d.equations).Opens}
    (hW : W ≤ parameter d.equations ⁻¹ᵁ B) (z : Γ(X,B)) :
    Tangent.d (π₁ d.equations) (((parameter d.equations).appLE B W hW).hom z) = 0 := by
  rw [← parameter_left]
  exact Omega.derivation_appLE _ (Omega.universalDerivation _) _ _ hW z

theorem jacobian_change [Smooth (π₁ d.equations)] (j : Fin (d.N+1)) (v : Fin (r+1)) :
    ∑ t, (l.appLE _ A (h.trans (Scheme.Hom.preimage_mono l b))).hom (Q.jacobian j t) *
      P.c.directionChange Q.c l (h.trans (Scheme.Hom.preimage_mono l a))
        (h.trans (Scheme.Hom.preimage_mono l b)) t v =
    (l.appLE B A h).hom (P.ratio Q a b) *
      (l.appLE _ A (h.trans (Scheme.Hom.preimage_mono l a))).hom (P.jacobian j v) := by
  haveI := isLocallyFree_omega_of_smooth (π₁ d.equations)
  haveI := Omega_isFiniteType (π₁ d.equations)
  let W := P.common Q B
  have hW : A ≤ (l ≫ seed d.equations) ⁻¹ᵁ W :=
    h.trans (Scheme.Hom.preimage_mono l (P.common_seed Q a b))
  have hB : W ≤ parameter d.equations ⁻¹ᵁ B := inf_le_right
  have e : (parameter d.equations).appLE B W hB ≫
      (l ≫ seed d.equations).appLE W A hW = l.appLE B A h := by
    rw [Scheme.Hom.appLE_comp_appLE]
    have hx (g : Y ⟶ X) (e : g = l) (a : A ≤ g ⁻¹ᵁ B) :
        g.appLE B A a = l.appLE B A h := by subst g; rfl
    exact hx _ (by rw [Category.assoc, parameter_section, Category.comp_id]) _
  have u : W ≤ P.c.domain := inf_le_left.trans inf_le_left
  have w : W ≤ Q.c.domain := inf_le_left.trans inf_le_right
  exact (P.c.slope_transition Q.c l (h.trans (Scheme.Hom.preimage_mono l a))
    (h.trans (Scheme.Hom.preimage_mono l b)) (P.w j) (Q.w j) u w hW _
    (base_constant hB (P.ratio Q a b)) (P.w_change Q a b u w hB j) v).trans
      (congrArg (· * _) (ConcreteCategory.congr_hom e _))

end Data.Chart
end Cone
end
end RationalCurves
