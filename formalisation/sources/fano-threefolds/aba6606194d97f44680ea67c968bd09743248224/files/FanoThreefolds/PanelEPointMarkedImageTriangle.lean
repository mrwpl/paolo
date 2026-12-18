import FanoThreefolds.PanelEPointAmbientMark

noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE

universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Carry the marked chart, its prime ideal and all its polynomial evaluations across
the same isomorphism over projective space. -/
theorem pointBase_marked_image_of_triangle {k : Type u} [Field k] {n : ℕ} {X Y : Scheme.{u}}
    (j : X ⟶ Proj (polyGrading k n)) (l : Y ⟶ Proj (polyGrading k n))
    [IsClosedImmersion j] [IsClosedImmersion l] (e : X ≅ Y) (triangle : e.hom ≫ l = j)
    (i : Fin (n+1)) (x : X) (hx : x ∈ subschemeChart j i) (v : Fin n → k) :
    let U := subschemeChart j i
    let V := subschemeChart l i
    letI := ((chartPresentation j i).comp MvPolynomial.C).toAlgebra
    letI := ((chartPresentation l i).comp MvPolynomial.C).toAlgebra
    ∀ a : Γ(X,U) →ₐ[k] k,
      RingHom.ker a = ((isAffineOpen_subschemeChart j i).primeIdealOf ⟨x,hx⟩).asIdeal →
      (∀ p, a (chartPresentation j i p) = MvPolynomial.aeval v p) →
      ∃ (hy : e.hom x ∈ V) (b : Γ(Y,V) →ₐ[k] k),
        RingHom.ker b = ((isAffineOpen_subschemeChart l i).primeIdealOf ⟨e.hom x,hy⟩).asIdeal ∧
        ∀ p, b (chartPresentation l i p) = MvPolynomial.aeval v p := by
  subst j
  dsimp only
  intro a point values
  have hy : e.hom x ∈ subschemeChart l i := hx
  obtain ⟨b,kernel,comparison⟩ := pointBase_image_chart_evaluation e.hom l i x hx v a point values
  exact ⟨hy,b,kernel,comparison⟩

end FanoThreefolds.PanelE
