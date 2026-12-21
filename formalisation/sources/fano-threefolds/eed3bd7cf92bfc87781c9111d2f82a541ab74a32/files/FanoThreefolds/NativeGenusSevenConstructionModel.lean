import FanoThreefolds.PanelGRegularCutTarget
import FanoThreefolds.PanelBProposal

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u

namespace FanoThreefolds.PanelE.GenusSeven
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Half-spin coordinates are the scalar, ten entries of an alternating five by five
matrix in lexicographic order, and its five signed complementary Pfaffians. -/
noncomputable def quadraticMonomial (k : Type u) [Field k] (i j : Fin 16) :
    polyGrading k 15 2 :=
  ⟨X i * X j, (isHomogeneous_X k i).mul (isHomogeneous_X k j)⟩

/-- The ten Cartan quadrics: scalar times the five last coordinates equals
the vector of signed four by four Pfaffians, and the alternating matrix annihilates it. -/
noncomputable def cartanQuadrics (k : Type u) [Field k] : Fin 10 → polyGrading k 15 2 :=
  let q := quadraticMonomial k
  ![q 0 11 - (q 5 10 - q 6 9 + q 7 8),
    q 0 12 + (q 2 10 - q 3 9 + q 4 8),
    q 0 13 - (q 1 10 - q 3 7 + q 4 6),
    q 0 14 + (q 1 9 - q 2 7 + q 4 5),
    q 0 15 - (q 1 8 - q 2 6 + q 3 5),
    q 1 12 + q 2 13 + q 3 14 + q 4 15,
    -(q 1 11) + q 5 13 + q 6 14 + q 7 15,
    -(q 2 11) - q 5 12 + q 8 14 + q 9 15,
    -(q 3 11) - q 6 12 - q 8 13 + q 10 15,
    -(q 4 11) - q 7 12 - q 9 13 - q 10 14]

/-- The split spinor tenfold in its half-spin embedding. -/
noncomputable def spinorIdeal (k : Type u) [Field k] :
    (AlgebraicGeometry.Proj (polyGrading k 15)).IdealSheafData :=
  ⨆ i : Fin 10, PanelG.RegularCut.equationIdeal (cartanQuadrics k i)

/-- Scheme-theoretic intersection with seven hyperplanes of the half-spin space. -/
noncomputable def sectionIdeal {k : Type u} [Field k] (L : Fin 7 → polyGrading k 15 1) :
    (AlgebraicGeometry.Proj (polyGrading k 15)).IdealSheafData :=
  spinorIdeal k ⊔ ⨆ i : Fin 7, PanelG.RegularCut.equationIdeal (L i)

end FanoThreefolds.PanelE.GenusSeven
