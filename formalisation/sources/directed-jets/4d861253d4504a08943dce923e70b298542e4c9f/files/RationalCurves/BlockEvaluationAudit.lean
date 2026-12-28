import RationalCurves.BlockTransport

/-! Each tensor entry on a test scheme is the evaluation of the actual
product of the k!/(q+1) weight-(q+1) coordinate sections. Spell out
the two frame choices and the scalar law on their common restriction. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Ambient Ambient.Block
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (Ambient.Block.size q) → Fin r)

theorem product_expanded :
    (algebra L k r).ofPiece A k.factorial (coeff h a q I) =
      ∏ t, variableSection k r h a q (I t) :=
  coeff_eq h a q I

variable {Z : Scheme.{u}} (j : Z ⟶ (space L k r).left) {D : Z.Opens}
    (l : D ≤ (j ≫ (space L k r).hom) ⁻¹ᵁ A)

theorem evaluation_expanded :
    entry h a q I j l =
      pullbackSectionsOn j (twist L k r k.factorial) ((space L k r).hom ⁻¹ᵁ A) D l
        ((ProjectiveSections.compare (algebra L k r) k.factorial).app A (coeff h a q I)) := rfl

theorem frame_expanded (g : IsFrame L V y) (b : A ≤ V) (z : Γ(C,A))
    (e : L.res a x = z • L.res b y) :
    entry g b q I j l =
      (((j ≫ (space L k r).hom).appLE A D l).hom z ^ (k.factorial / (q.val+1))) •
        entry h a q I j l :=
  entry_change h a q I j l g b z e

#check product_expanded
#check evaluation_expanded
#check frame_expanded
#print axioms Ambient.Block.size
#print axioms Ambient.Block.size_mul
#print axioms Ambient.Block.positive
#print axioms Ambient.Block.word
#print axioms Ambient.Block.weight
#print axioms Ambient.Block.coeff
#print axioms Ambient.Block.coeff_eq
#print axioms Ambient.Block.local_word
#print axioms Ambient.Block.pure_word
#print axioms Ambient.Block.coeff_res
#print axioms Ambient.Block.coeff_change
#print axioms Ambient.Block.value
#print axioms Ambient.Block.value_res
#print axioms Ambient.Block.value_change
#print axioms Ambient.Block.entry
#print axioms Ambient.Block.entry_res
#print axioms Ambient.Block.entry_change
#print axioms product_expanded
#print axioms evaluation_expanded
#print axioms frame_expanded
end
end RationalCurves
