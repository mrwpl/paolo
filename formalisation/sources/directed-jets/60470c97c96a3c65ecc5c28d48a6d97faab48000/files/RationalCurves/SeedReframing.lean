import RationalCurves.FreeFrameComparison
import RationalCurves.PointAtSeed

/-! Compatibility of the centre and line-frame changes. -/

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

theorem parameter_section (d : Data i) : seed d.equations ≫ parameter d.equations = 𝟙 X := by
  rw [parameter_left,seed_left]

def common (B : X.Opens) : (punctured d.equations).Opens :=
  (P.c.domain ⊓ Q.c.domain) ⊓ parameter d.equations ⁻¹ᵁ B

include a b in
theorem common_seed : B ≤ seed d.equations ⁻¹ᵁ P.common Q B := by
  change B ≤ (seed d.equations ⁻¹ᵁ P.c.domain ⊓ seed d.equations ⁻¹ᵁ Q.c.domain) ⊓
    seed d.equations ⁻¹ᵁ (parameter d.equations ⁻¹ᵁ B)
  refine le_inf (le_inf (a.trans P.c.section_mem) (b.trans Q.c.section_mem)) ?_
  rw [← Scheme.Hom.comp_preimage,parameter_section]
  exact le_rfl

theorem seed_res {W : (punctured d.equations).Opens}
    (u : W ≤ P.c.domain) (h : B ≤ seed d.equations ⁻¹ᵁ W)
    (x : Γ(punctured d.equations,P.c.domain)) :
    (seed d.equations).appLE W B h (restriction u x) = restriction a (P.c.σ x) := by
  have e : (punctured d.equations).presheaf.map (homOfLE u).op ≫
      (seed d.equations).appLE W B h = (seed d.equations).appLE _ _ P.c.section_mem ≫
        X.presheaf.map (homOfLE a).op := by
    rw [Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom e x

theorem seed_change (j : Fin (d.N+1)) :
    restriction b (Q.seedValues j) = P.ratio Q a b * restriction a (P.seedValues j) := by
  let W := P.common Q B
  have u : W ≤ P.c.domain := inf_le_left.trans inf_le_left
  have v : W ≤ Q.c.domain := inf_le_left.trans inf_le_right
  have h := P.common_seed Q a b
  have w : W ≤ parameter d.equations ⁻¹ᵁ B := inf_le_right
  have he : (parameter d.equations).appLE _ _ w ≫ (seed d.equations).appLE _ _ h =
      𝟙 (X.presheaf.obj (Opposite.op B)) := by
    rw [Scheme.Hom.appLE_comp_appLE]
    have hx (u : X ⟶ X) (e : u = 𝟙 X) (a : B ≤ u ⁻¹ᵁ B) :
        u.appLE B B a = 𝟙 _ := by
      subst u
      simp [Scheme.Hom.appLE]
      exact X.presheaf.map_id _
    exact hx _ (parameter_section d) _
  have eq := congrArg ((seed d.equations).appLE W B h).hom
    (P.w_change Q a b u v w j)
  rw [map_mul] at eq
  exact (Q.seed_res b v h _).symm.trans (eq.trans (congrArg₂ (· * ·)
    (ConcreteCategory.congr_hom he _) (P.seed_res a u h _)))

end Data.Chart
end Cone
end
end RationalCurves
