import FanoThreefolds.NativeGenusSixConstructionTarget
import FanoThreefolds.NativeGenusSixConstructionVertexPoint

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.GenusSix.Existence
noncomputable section

/-- Each degree-two monomial in the eleven cone coordinates occurs once. -/
abbrev QuadIndex := {p : Fin 11 × Fin 11 // p.1 ≤ p.2}

/-- Three ordered rows of width n and the ambient quadratic coefficients. -/
abbrev Index (n : ℕ) := (Fin 3 × Fin n) ⊕ QuadIndex
abbrev Space (k : Type u) [CommRing k] (n : ℕ) : Scheme.{u} :=
  Spec (.of (MvPolynomial (Index n) k))

variable {K : Type u} [Field K] {n : ℕ}

/-- The morphism attached to an arbitrary tuple of coefficients over k. -/
def coefficientPoint (k : Type u) [Field k] [Algebra k K] (a : Index n → K) :
    Spec (.of K) ⟶ Space k n :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K) a))

/-- Ordinary rows use all eleven columns. Special rows use the ten successor columns. -/
def rows (a : Index n → K) (column : Fin n → Fin 11) : Fin 3 → polyGrading K 10 1 :=
  fun i => ⟨∑ j : Fin n, C (a (Sum.inl (i,j))) * X (column j),
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ (column j)⟩

/-- The ambient equation is restricted to the plane via its degree-two section. -/
def quadric (a : Index n → K) : polyGrading K 10 2 :=
  ⟨∑ t : QuadIndex, C (a (Sum.inr t)) * (X t.val.1 * X t.val.2),
    IsHomogeneous.sum _ _ _ fun t _ =>
      ((isHomogeneous_X K t.val.1).mul (isHomogeneous_X K t.val.2)).C_mul _⟩

/-- The actual closed intersection with its original projective embedding and polarization. -/
def FibreConclusion (L : Fin 3 → polyGrading K 10 1) (F : polyGrading K 10 2) : Prop :=
  let q := restrictQuadric L F
  let I := sectionIdeal L q
  let j := I.subschemeι
  let s := j ≫ projToSpecCoeff K 10
  LinearIndependent K L ∧ Vertex.point K ∉ Set.range j ∧
    Nonempty I.subscheme ∧ topologicalKrullDim I.subscheme = 3 ∧
    SmoothOfRelativeDimension 3 s ∧ SuppliedIdentification s j L q ∧ ModelConclusion s j

end
end FanoThreefolds.PanelE.GenusSix.Existence
