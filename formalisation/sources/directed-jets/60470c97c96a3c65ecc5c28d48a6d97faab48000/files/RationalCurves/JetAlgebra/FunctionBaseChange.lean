import MiyaokaMori.AlgebraicGeometry.Modules.Algebra.PushforwardQcAlgebraMap
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ModulesPullbackCompMonoidal

/-! Pull back an actual linear family of functions along a commutative
square. Only the pullback/pushforward adjunction and pullback of the
structure sheaf are needed; no flatness assumption is introduced. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {W Z Y X : Scheme.{u}} (g : W ⟶ Z) (p : Z ⟶ X) (q : W ⟶ Y) (f : Y ⟶ X)
  (h : g ≫ p = q ≫ f) {M : X.Modules}
  (φ : M ⟶ Scheme.QCAlgebra.pushforwardStructureSheaf.obj p)

def baseChangeFunctionFunctional : (Scheme.Modules.pullback q).obj
    ((Scheme.Modules.pullback f).obj M) ⟶ SheafOfModules.unit W.ringCatSheaf :=
  (pullbackComp q f).hom.app M ≫ (pullbackCongr h.symm).hom.app M ≫
    (pullbackComp g p).inv.app M ≫
    (Scheme.Modules.pullback g).map
      (((pullbackPushforwardAdjunction p).homEquiv _ _).symm φ) ≫
    (pullbackUnitIso g).hom

def baseChangeFunctionHom : (Scheme.Modules.pullback f).obj M ⟶
    Scheme.QCAlgebra.pushforwardStructureSheaf.obj q :=
  (pullbackPushforwardAdjunction q).homEquiv _ _
    (baseChangeFunctionFunctional g p q f h φ)

theorem baseChangeFunctionHom_adjoint :
    ((pullbackPushforwardAdjunction q).homEquiv _ _).symm
      (baseChangeFunctionHom g p q f h φ) = baseChangeFunctionFunctional g p q f h φ :=
  Equiv.symm_apply_apply _ _

end
end RationalCurves.JetAlgebra
