import FanoThreefolds.PanelBRemainingProposals

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily

/-- The fixed universal cubic has the supplied actual cubic as its polarized
Cartesian fiber over its actual projective coefficient point, in the original universe. -/
def CubicFiberStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (F : polyGrading K 4 3) (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0),
    HasCubicFiber k K F a ha

end FanoThreefolds.PanelB.CubicFamily

namespace FanoThreefolds.PanelBAudit

/-- Independent expansion of the actual Cartesian square, ambient triangle,
original-field triangle and original polynomial hyperplane. -/
def ExpandedCubicFiberStatement : Prop :=
  ∀ (R E : Type u) [Field R] [Field E] [Algebra R E]
    (Q : polyGrading E 4 3) (m : PanelB.CubicFamily.CoefficientIndex)
    (hm : Q.val.coeff m.2.val ≠ 0),
    let inclusion := (cubicIdeal E Q).subschemeι
    let point := PanelB.CubicFamily.Points.coefficientPoint E
      (fun e => Q.val.coeff e.2.val) m hm ≫ PanelB.CubicFamily.coefficientScalarMap R E
    (point ≫ PanelB.CubicFamily.coefficientStructure R =
      Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧
      ∃ g : (cubicIdeal E Q).subscheme ⟶ (PanelB.CubicFamily.universalIdeal R).subscheme,
        IsPullback g (inclusion ≫ projToSpecCoeff E 4)
          ((PanelB.CubicFamily.universalIdeal R).subschemeι ≫ PanelB.CubicFamily.secondProjection R)
          point ∧
        g ≫ (PanelB.CubicFamily.universalIdeal R).subschemeι ≫
          PanelB.CubicFamily.firstProjection R = inclusion ≫ PanelB.CubicFamily.ambientScalarMap R E ∧
        Nonempty ((Scheme.Modules.pullback g).obj
          ((Scheme.Modules.pullback ((PanelB.CubicFamily.universalIdeal R).subschemeι ≫
            PanelB.CubicFamily.firstProjection R)).obj
            (twistingSheaf (polyGrading R 4) (1 : ℤ))) ≅
          (Scheme.Modules.pullback inclusion).obj (twistingSheaf (polyGrading E 4) (1 : ℤ)))

set_option maxRecDepth 8000 in
example : PanelB.CubicFamily.CubicFiberStatement.{u} = ExpandedCubicFiberStatement.{u} := rfl

end FanoThreefolds.PanelBAudit
