import RationalCurves.WeightedLineSum
import RationalCurves.AmbientTransitions

/-! Identify the actual scalar in the ambient transitions after an
arbitrary base change to the regular locus. -/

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
  [V.IsCoherent] [Mono i] (d : Data i)

open Jets

namespace Data.Param
variable {d} {n r k : ℕ} (P Q : d.Param n r k) {Y : Scheme.{u}} (l : Y ⟶ X)
    {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base) (b : A ≤ l ⁻¹ᵁ Q.patch.c.base)

def generator :=
  pullbackSectionsOn l (M d.e) _ _ (le_refl (l ⁻¹ᵁ P.patch.c.base)) P.patch.generator

theorem frame : IsFrame ((Scheme.Modules.pullback l).obj (M d.e))
    (l ⁻¹ᵁ P.patch.c.base) (P.generator l) :=
  frame_on _ _ P.patch.frame

theorem generator_res {B : X.Opens} (p : B ≤ P.patch.c.base) (h : A ≤ l ⁻¹ᵁ B) :
    ((Scheme.Modules.pullback l).obj (M d.e)).res a (P.generator l) =
      pullbackSectionsOn l (M d.e) B A h ((M d.e).res p P.patch.generator) :=
  pullbackSectionsOn_restrict _ _ le_rfl h p a P.patch.generator

theorem generator_change :
    ((Scheme.Modules.pullback l).obj (M d.e)).res a (P.generator l) =
      P.scale Q l a b • ((Scheme.Modules.pullback l).obj (M d.e)).res b (Q.generator l) := by
  have h : A ≤ l ⁻¹ᵁ (P.patch.c.base ⊓ Q.patch.c.base) := le_inf a b
  rw [P.generator_res l a inf_le_left h,Q.generator_res l b inf_le_right h,scale,
    Chart.factor,← pullbackSectionsOn_smul_native,P.patch.ratio_eq]

end Data.Param
end Cone
end
end RationalCurves
