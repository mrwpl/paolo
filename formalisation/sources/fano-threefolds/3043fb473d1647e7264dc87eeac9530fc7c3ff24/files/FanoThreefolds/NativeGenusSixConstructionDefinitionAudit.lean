import FanoThreefolds.NativeGenusSixConstructionIntersection

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u

namespace FanoThreefolds.PanelE.GenusSix

attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.recognitionDivisorInvertible

variable (k : Type u) [Field k] (L : Fin 3 → polyGrading k 10 1)

example (i : Fin 5) :
    coneQuadric k i =
      (⟨MvPolynomial.rename (Fin.succ : Fin 10 → Fin 11) (PanelB.pluckerQuadrics k i).val,
        MvPolynomial.IsHomogeneous.rename_isHomogeneous (PanelB.pluckerQuadrics k i).property⟩ :
        polyGrading k 10 2) := rfl

example : coneIdeal k =
    ⨆ a : Fin 5, PanelG.RegularCut.equationIdeal (coneQuadric k a) := rfl

example : linearIdeal L =
    ⨆ a : Fin 3, PanelG.RegularCut.equationIdeal (L a) := rfl

example : QuadraticSection L =
    Γ(PanelG.RegularCut.cutTwist (linearIdeal L).subschemeι 2, ⊤) := rfl

example (F : polyGrading k 10 2) : restrictQuadric L F =
    pullbackGlobalSections (linearIdeal L).subschemeι (twistingSheaf (polyGrading k 10) 2)
      (degreeSection (polyGrading k 10) 2 F) := rfl

example (q : QuadraticSection L) :
    letI := PanelG.RegularCut.cutTwistInvertible (linearIdeal L).subschemeι (2 : ℤ)
    quadricIdeal L q =
      zeroScheme (linearIdeal L).subscheme
        (PanelG.RegularCut.cutTwist (linearIdeal L).subschemeι 2) q := rfl

example (q : QuadraticSection L) : sectionIdeal L q =
    coneIdeal k ⊔ ((quadricIdeal L q).subschemeι ≫ (linearIdeal L).subschemeι).ker := rfl

end FanoThreefolds.PanelE.GenusSix
