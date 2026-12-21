import FanoThreefolds.PanelGRegularCutTarget
import FanoThreefolds.PanelBProposal
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import Mathlib.LinearAlgebra.Matrix.Rank

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
universe u

namespace FanoThreefolds.PanelE.GenusTwelve
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Form (k : Type u) := Matrix (Fin 7) (Fin 7) k
abbrev Net (k : Type u) := Fin 3 → Form k

/-- Every nonzero member of the projective net has maximal alternating rank,
including after extension to an algebraically closed field. -/
def Admissible {k : Type u} [Field k] (B : Net k) : Prop :=
  (∀ t i, B t i i = 0) ∧ (∀ t i j, B t i j = -B t j i) ∧
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (a : Fin 3 → K),
    a ≠ 0 → Matrix.rank (∑ t : Fin 3, a t • (B t).map (algebraMap k K)) = 6

/-- The library parametrizes rank-three quotients of a free module of rank
seven by Grassmannian.scheme 4 7. The rows span the corresponding three-plane
in the dual coordinate space. Its Plücker coordinates use all ordered triples. -/
abbrev orderedDimension := Grassmannian.pluckerDim 4 7

abbrev Plane (k : Type u) [Field k] :=
  AlgebraicGeometry.Proj (polyGrading k orderedDimension)

def grassmannianIdeal (k : Type u) [Field k] : (Plane k).IdealSheafData :=
  (Grassmannian.pluckerMap.{u} 4 7).ker.comap
    ((polynomialComparison k orderedDimension).iso.inv ≫
      projectiveSpaceOver.toIntegralAtUniverse orderedDimension (Spec (.of k)))

/-- The c-th coordinate of contraction of a Plücker trivector with B.
Only i < j contributes, with the sign included in the ordered minor pᵢⱼ꜀. -/
def contraction {k : Type u} [Field k] (B : Form k) (c : Fin 7) :
    polyGrading k orderedDimension 1 :=
  ∑ q : Fin 3 ↪ Fin 7, if q 0 < q 1 ∧ q 2 = c then
    B (q 0) (q 1) • (⟨MvPolynomial.X (Grassmannian.pluckerIndexEquiv 4 7 q),
      MvPolynomial.isHomogeneous_X k _⟩ : polyGrading k orderedDimension 1)
    else 0

/-- Common isotropic three-planes cut out scheme-theoretically in the
Plücker Grassmannian by the three vector-valued contractions. -/
def sectionIdeal {k : Type u} [Field k] (B : Net k) : (Plane k).IdealSheafData :=
  grassmannianIdeal k ⊔ ⨆ t : Fin 3, ⨆ c : Fin 7,
    PanelG.RegularCut.equationIdeal (contraction (B t) c)

end
end FanoThreefolds.PanelE.GenusTwelve
