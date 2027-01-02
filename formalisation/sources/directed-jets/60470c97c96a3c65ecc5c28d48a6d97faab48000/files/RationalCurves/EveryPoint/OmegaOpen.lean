import RationalCurves.EveryPoint.OmegaTest
import RationalCurves.EveryPoint.Mobile

/-! Pass from the generic chart to an arbitrary affine containing
the generic image. This also handles a chart chosen at a special point. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
open Pfaffian
variable {K : Type u} [Field K] {X S : Scheme.{u}} [IsIntegral S]
    [X.Over (Spec (CommRingCat.of K))] [S.Over (Spec (CommRingCat.of K))]
    {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
    {U A : X.Opens} (g : S ⟶ X)

theorem atGeneric_res (j : A ≤ U) (ha : g (genericPoint S) ∈ A) :
    (atGeneric g A ha).comp (restriction j) = atGeneric g U (j ha) := by
  ext a
  change S.presheaf.germ _ _ ha ((X.presheaf.map (homOfLE j).op ≫ g.app A) a) = _
  rw [g.naturality,CommRingCat.comp_apply,S.presheaf.germ_res_apply]
  rfl

def Kills {F : Type u} [Field F] [Algebra K F]
    (i : V ⟶ Tangent.fields (overField K X)) (a : Γ(X,U) →+* F)
    (D : Derivation K F F) : Prop :=
  ∀ z : Γ(Omega (overField K X),U) →ₛₗ[a] F, Eval a D z →
    ∀ w, (transpose i).app U w = 0 → z w = 0

theorem kills_change_chart {n r : ℕ}
    (hg : g ≫ overField K X = overField K S)
    [Algebra K S.functionField] (hK : Data.Chart.constantsAt K S = algebraMap K S.functionField)
    (D : Derivation K S.functionField S.functionField)
    (h₁ : g (genericPoint S) ∈ A) (h₂ : g (genericPoint S) ∈ U)
    (ha : IsAffineOpen U)
    (c : SplitFrame i A r) (b : BundleFrame (Omega (overField K X)) A (Fin n))
    (H : Kills i (atGeneric g A h₁) D) :
    Kills i (atGeneric g U h₂) D := by
  obtain ⟨L,hl,hx,h⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show g (genericPoint S) ∈ A ⊓ U from ⟨h₁,h₂⟩)
  have hL : IsAffineOpen L := hl
  have j : L ≤ A := h.trans inf_le_left
  have k : L ≤ U := h.trans inf_le_right
  obtain ⟨z,hz⟩ := Extension.forms_on_affine hL (atGeneric g L hx)
    ((atGeneric_field g hg L hx).trans hK) D
  obtain ⟨z₁,h₁',e₁⟩ := eval_restrict j (atGeneric_res g j hx) z (D := D) hz
  obtain ⟨z₂,h₂',e₂⟩ := eval_restrict k (atGeneric_res g k hx) z (D := D) hz
  intro z' hz' w hw
  rw [eval_unique ha z' z₂ hz' h₂',e₂]
  apply restrict_annihilator c j b z
  · intro v hv
    rw [← e₁]
    exact H z₁ h₁' v hv
  · rw [res_apply,hw]
    exact map_zero (sectionRes (dualSheaf V) k)

end EveryPoint
end
end RationalCurves
