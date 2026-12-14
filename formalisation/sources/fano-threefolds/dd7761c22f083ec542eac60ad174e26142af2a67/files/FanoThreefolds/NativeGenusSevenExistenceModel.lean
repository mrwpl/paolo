import FanoThreefolds.NativeGenusSevenConstructionModel

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.GenusSeven.Existence
noncomputable section

abbrev Index := Fin 7 × Fin 16
abbrev Space (k : Type u) [CommRing k] : Scheme.{u} :=
  Spec (.of (MvPolynomial Index k))
abbrev Form (k : Type u) [Field k] := polyGrading k 15 1

/-- The point classifying the coefficients of the seven given half-spin hyperplanes. -/
def coefficientPoint (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 7 → Form K) : Spec (.of K) ⟶ Space k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K)
    (fun a : Index => (L a.1).val.coeff (Finsupp.single a.2 1))))

end
end FanoThreefolds.PanelE.GenusSeven.Existence
