import RationalCurves.BlockEvaluation

/-! Pull the actual twist sections back to an arbitrary test scheme.
The same frame power occurs in this formula on every test scheme. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

namespace Block
variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (size q) → Fin r)
variable {Z : Scheme.{u}} (j : Z ⟶ (space L k r).left) {D E : Z.Opens}
    (l : D ≤ (j ≫ (space L k r).hom) ⁻¹ᵁ A)

def entry : Γ((Scheme.Modules.pullback j).obj (twist L k r k.factorial),D) :=
  pullbackSectionsOn j _ _ _ l (value h a q I)

theorem entry_res (t : B ≤ A) (s : E ≤ D) (l' : E ≤ (j ≫ (space L k r).hom) ⁻¹ᵁ B) :
    ((Scheme.Modules.pullback j).obj (twist L k r k.factorial)).res s (entry h a q I j l) =
    entry h (t.trans a) q I j l' := by
  have e := pullbackSectionsOn_restrict j (twist L k r k.factorial)
    (V := (space L k r).hom ⁻¹ᵁ A) l l' (show (space L k r).hom ⁻¹ᵁ B ≤ _ from fun _ hz => t hz)
      s (value h a q I)
  exact e.trans (congrArg (pullbackSectionsOn j (twist L k r k.factorial)
    ((space L k r).hom ⁻¹ᵁ B) E l') (value_res h a q I t))

theorem entry_change (g : IsFrame L V y) (b : A ≤ V) (z : Γ(C,A))
    (e : L.res a x = z • L.res b y) :
    entry g b q I j l = (((j ≫ (space L k r).hom).appLE A D l).hom z ^ size q) •
      entry h a q I j l := by
  unfold entry
  rw [value_change h a q I g b z e,pullbackSectionsOn_smul_native,← map_pow,
    Scheme.Hom.comp_appLE]
  rfl

end Block
end
end RationalCurves.Ambient
