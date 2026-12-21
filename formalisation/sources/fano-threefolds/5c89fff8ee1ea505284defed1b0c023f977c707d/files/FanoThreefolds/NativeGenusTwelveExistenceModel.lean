import FanoThreefolds.NativeGenusTwelveConstructionTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Existence
noncomputable section

/-- Three ordered alternating forms, with one coefficient above the
diagonal for each pair of distinct coordinates in increasing order. -/
abbrev Index := Fin 3 × {p : Fin 7 × Fin 7 // p.1 < p.2}

abbrev Space (k : Type u) [CommRing k] : Scheme.{u} :=
  Spec (.of (MvPolynomial Index k))

/-- Evaluation at an actual tuple of coefficients. -/
def coefficientPoint (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (a : Index → K) : Spec (.of K) ⟶ Space k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K) a))

/-- Fill the lower triangle by skew symmetry, with zero diagonal. -/
def netOf {R : Type u} [CommRing R] (a : Index → R) : Net R :=
  fun r => Matrix.of fun i j =>
    if h : i < j then a (r, ⟨(i, j), h⟩)
    else if h : j < i then -a (r, ⟨(j, i), h⟩)
    else 0

/-- The fibre is the scheme cut out on the Plücker Grassmannian
by contraction against the three forms. -/
def FibreConclusion {K : Type u} [Field K] (B : Net K) : Prop :=
  let I := sectionIdeal B
  let j := I.subschemeι
  let s := j ≫ projToSpecCoeff K orderedDimension
  Admissible B ∧ Nonempty I.subscheme ∧ topologicalKrullDim I.subscheme = 3 ∧
    SmoothOfRelativeDimension 3 s ∧ SuppliedIdentification s j B ∧ ModelConclusion s j

end
end FanoThreefolds.PanelE.GenusTwelve.Existence
