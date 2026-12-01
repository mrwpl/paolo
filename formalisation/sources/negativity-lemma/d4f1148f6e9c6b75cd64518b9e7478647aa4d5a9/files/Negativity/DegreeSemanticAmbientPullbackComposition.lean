import Negativity.DegreeSemanticAmbientPullbackInvertible

/-! The affine-local pullback of the associated Cartier sheaf is the
restriction of its actual pullback along the original morphism. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

def CartierPresentation.associatedPullback_restrictIso
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (V : C.Opens) :
    (Scheme.Modules.pullback V.ι).obj
        ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf) ≅
      (Scheme.Modules.pullback (V.ι ≫ i)).obj P.associatedModuleSheaf :=
  (Scheme.Modules.pullbackComp V.ι i).app P.associatedModuleSheaf

end Negativity
