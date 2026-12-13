import FanoThreefolds.NativeGenusNineConstructionTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.GenusNine
namespace Existence
noncomputable section

abbrev Index := Fin 3 × Fin 14
abbrev Space (k : Type u) [CommRing k] : Scheme.{u} :=
  Spec (.of (MvPolynomial Index k))
abbrev Form (k : Type u) [Field k] := polyGrading k 13 1

/-- The actual coefficient point of an ordered triple over an extension of the base field. -/
def coefficientPoint (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 3 → Form K) : Spec (.of K) ⟶ Space k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K)
    (fun a : Index => (L a.1).val.coeff (Finsupp.single a.2 1))))

/-- A smooth coefficient open with a rational point over the original field. All fibers
specified here are literal linear sections in primitive Plücker coordinates. -/
def GenusNineExistenceStatement : Prop :=
  Fintype.card Index = 42 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Space k).Opens,
      (∃ L : Fin 3 → Form k, coefficientPoint k L (IsLocalRing.closedPoint k) ∈ U) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K] (L : Fin 3 → Form K),
        coefficientPoint k L (IsLocalRing.closedPoint K) ∈ U →
        LinearIndependent K L ∧ Nonempty (sectionIdeal K L).subscheme ∧
        topologicalKrullDim (sectionIdeal K L).subscheme = 3 ∧
        SmoothOfRelativeDimension 3 ((sectionIdeal K L).subschemeι ≫ projToSpecCoeff K 13) ∧
        ModelConclusion (sectionIdeal K L).subschemeι

end
end Existence
end FanoThreefolds.PanelE.GenusNine
