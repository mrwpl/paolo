import FanoThreefolds.PanelGRegularCutTarget
import FanoThreefolds.PanelBProposal

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u

namespace FanoThreefolds.PanelE.GenusTen
attribute [local instance] MvPolynomial.gradedAlgebra

/-- In the ordered basis 0,1,2,3,4,5,6 use the split three-form
φ = e⁰¹⁴ + e⁰²⁵ + e⁰³⁶ + e¹²³ + e⁴⁵⁶.
For p = ∑ i<j pᵢⱼ eᵢ ∧ eⱼ, the t-th entry is ∑ i<j φ(eᵢ,eⱼ,eₜ) pᵢⱼ.
With volume e⁰¹²³⁴⁵⁶ the pairing (ιᵤφ) ∧ (ιᵥφ) ∧ φ has entry -6 at (0,0)
and three hyperbolic blocks with off-diagonal 3 on (1,4), (2,5), (3,6). -/
def splitContraction {V : Type*} [AddCommGroup V] (p : Fin 7 → Fin 7 → V) : Fin 7 → V :=
  ![p 1 4 + p 2 5 + p 3 6,
    -(p 0 4) + p 2 3, -(p 0 5) - p 1 3, -(p 0 6) + p 1 2,
    p 0 1 + p 5 6, p 0 2 - p 4 6, p 0 3 + p 4 5]

/-- Free Plücker entries in the kernel of the split contraction, in coordinate order.
The first six are the off-diagonal entries of the mixed three by three block. -/
def adjointCoordinates {V : Type*} (p : Fin 7 → Fin 7 → V) : Fin 14 → V :=
  ![p 1 5, p 1 6, p 2 4, p 2 6, p 3 4, p 3 5,
    p 2 3, p 1 3, p 1 2, p 5 6, p 4 6, p 4 5, p 1 4, p 2 5]

/-- Solve the seven contraction equations for p₀₁ through p₀₆ and p₃₆.
The remaining entries give the fourteen coordinates of the adjoint projective space. -/
def adjointPlucker {V : Type*} [AddCommGroup V] (x : Fin 14 → V) : Fin 7 → Fin 7 → V :=
  ![![0, -x 9, x 10, -x 11, x 6, -x 7, x 8],
    ![x 9, 0, x 8, x 7, x 12, x 0, x 1],
    ![-x 10, -x 8, 0, x 6, x 2, x 13, x 3],
    ![x 11, -x 7, -x 6, 0, x 4, x 5, -(x 12 + x 13)],
    ![-x 6, -x 12, -x 2, -x 4, 0, x 11, x 10],
    ![x 7, -x 0, -x 13, -x 5, -x 11, 0, x 9],
    ![-x 8, -x 1, -x 3, x 12 + x 13, -x 10, -x 9, 0]]

/-- All increasing four-tuples in lexicographic order, with Pfaffian signs +, -, +.
The product is explicit so the same list works for multiplication of homogeneous forms. -/
def pluckerPfaffians {V W : Type*} [AddCommGroup W] (mul : V → V → W)
    (p : Fin 7 → Fin 7 → V) : Fin 35 → W :=
  let q (a b c d : Fin 7) :=
    mul (p a b) (p c d) - mul (p a c) (p b d) + mul (p a d) (p b c)
  ![q 0 1 2 3, q 0 1 2 4, q 0 1 2 5, q 0 1 2 6, q 0 1 3 4,
    q 0 1 3 5, q 0 1 3 6, q 0 1 4 5, q 0 1 4 6, q 0 1 5 6,
    q 0 2 3 4, q 0 2 3 5, q 0 2 3 6, q 0 2 4 5, q 0 2 4 6,
    q 0 2 5 6, q 0 3 4 5, q 0 3 4 6, q 0 3 5 6, q 0 4 5 6,
    q 1 2 3 4, q 1 2 3 5, q 1 2 3 6, q 1 2 4 5, q 1 2 4 6,
    q 1 2 5 6, q 1 3 4 5, q 1 3 4 6, q 1 3 5 6, q 1 4 5 6,
    q 2 3 4 5, q 2 3 4 6, q 2 3 5 6, q 2 4 5 6, q 3 4 5 6]

/-- The Plücker quadrics of Gr(2,7) restricted to the projectivized contraction kernel. -/
noncomputable def adjointQuadrics (k : Type u) [CommRing k] : Fin 35 → polyGrading k 13 2 :=
  let x : Fin 14 → polyGrading k 13 1 := fun i => ⟨X i, isHomogeneous_X k i⟩
  let mul (a b : polyGrading k 13 1) : polyGrading k 13 2 :=
    ⟨a.val * b.val, a.property.mul b.property⟩
  pluckerPfaffians mul (adjointPlucker x)

/-- The split adjoint G₂ scheme in its fourteen homogeneous coordinates. -/
noncomputable def adjointIdeal (k : Type u) [Field k] :
    (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData :=
  ⨆ i : Fin 35, PanelG.RegularCut.equationIdeal (adjointQuadrics k i)

/-- Scheme-theoretic section by the two supplied hyperplanes of the adjoint space. -/
noncomputable def sectionIdeal {k : Type u} [Field k] (L : Fin 2 → polyGrading k 13 1) :
    (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData :=
  adjointIdeal k ⊔ ⨆ i : Fin 2, PanelG.RegularCut.equationIdeal (L i)

end FanoThreefolds.PanelE.GenusTen
