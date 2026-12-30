import RationalCurves.BlockTransport
import RationalCurves.FrameDivision
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.FrameTensorPowSection
import MiyaokaMori.AlgebraicGeometry.Modules.FramePowIsFrame

/-! Tensor with the corresponding positive power of the line frame to
cancel the inverse power in the relative Proj evaluation. -/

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

def line : Z.Modules := moduleTensor ((Scheme.Modules.pullback j).obj (twist L k r k.factorial))
    (tensorPow ((Scheme.Modules.pullback (j ≫ (space L k r).hom)).obj L) (size q))

instance invertible : (line q j).IsLineBundle := by
  unfold line
  infer_instance

def piece : Γ(line q j,D) :=
  moduleTensorSection (entry h a q I j l)
    (framePow (pullbackSectionsOn (j ≫ (space L k r).hom) L A D l (L.res a x)) (size q))

theorem piece_res (t : B ≤ A) (s : E ≤ D) (l' : E ≤ (j ≫ (space L k r).hom) ⁻¹ᵁ B) :
    (line q j).res s (piece h a q I j l) = piece h (t.trans a) q I j l' := by
  let g := j ≫ (space L k r).hom
  have he : ((Scheme.Modules.pullback g).obj L).res s
      (pullbackSectionsOn g L A D l (L.res a x)) =
      pullbackSectionsOn g L B E l' (L.res t (L.res a x)) :=
    pullbackSectionsOn_restrict g L l l' t s (L.res a x)
  rw [L.res_res] at he
  unfold piece line
  rw [Fibre.tensor_res, entry_res h a q I j l t s l', framePow_res, he]

theorem piece_change (g : IsFrame L V y) (b : A ≤ V) :
    piece h a q I j l = piece g b q I j l := by
  let z := g.coord b (L.res a x)
  have e : L.res a x = z • L.res b y := (g.coord_smul_frame b _).symm
  unfold piece
  rw [entry_change h a q I j l g b z e,e,pullbackSectionsOn_smul_native,framePow_smul,
    moduleTensorSection_smul_left,moduleTensorSection_smul_right]

end Block
end
end RationalCurves.Ambient
