import RationalCurves.DirectionalReframing

/-! The change of unit pulled back to an arbitrary base. -/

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

variable (Q : d.Chart n r) {Y : Scheme.{u}} (l : Y ⟶ X)
    {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.c.base) (b : A ≤ l ⁻¹ᵁ Q.c.base)

def factor : Γ(Y,A) :=
  (l.appLE (P.c.base ⊓ Q.c.base) A (le_inf a b)).hom
    (P.ratio Q inf_le_left inf_le_right)

theorem factor_on {B : X.Opens} (p : B ≤ P.c.base) (q : B ≤ Q.c.base)
    (h : A ≤ l ⁻¹ᵁ B) :
    P.factor Q l a b = (l.appLE B A h).hom (P.ratio Q p q) := by
  have e := P.ratio_res Q (inf_le_left (a := P.c.base) (b := Q.c.base))
    inf_le_right (le_inf p q)
  rw [← e]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE l h (homOfLE (le_inf p q)).op) _).symm

theorem factor_id : P.factor P l a a = 1 := by
  rw [P.factor_on P l a a le_rfl le_rfl a, P.ratio_self,map_one]

theorem factor_mul (T : d.Chart n r) (u : A ≤ l ⁻¹ᵁ T.c.base) :
    P.factor Q l a b * Q.factor T l b u = P.factor T l a u := by
  let W := (P.c.base ⊓ Q.c.base) ⊓ T.c.base
  have p : W ≤ P.c.base := inf_le_left.trans inf_le_left
  have q : W ≤ Q.c.base := inf_le_left.trans inf_le_right
  have s : W ≤ T.c.base := inf_le_right
  have h : A ≤ l ⁻¹ᵁ W := le_inf (le_inf a b) u
  rw [P.factor_on Q l a b p q h,Q.factor_on T l b u q s h,P.factor_on T l a u p s h,
    ← map_mul,P.ratio_mul]

theorem factor_res {B : Y.Opens} (h : B ≤ A) :
    restriction h (P.factor Q l a b) = P.factor Q l (h.trans a) (h.trans b) := by
  unfold factor
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map l (le_inf a b) (homOfLE h).op) _

theorem toSmaller {B V : X.Opens} (p : B ≤ V) (h : A ≤ l ⁻¹ᵁ B) (x : Γ(X,V)) :
    (l.appLE B A h).hom (restriction p x) =
      (l.appLE V A (h.trans (Scheme.Hom.preimage_mono l p))).hom x := by
  exact ConcreteCategory.congr_hom (Scheme.Hom.map_appLE l h (homOfLE p).op) x

end Data.Chart
end Cone
end
end RationalCurves
