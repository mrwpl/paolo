import FanoThreefolds.PanelEPointMarkedCoordinates

open CategoryTheory AlgebraicGeometry Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE
universe u

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Pulling a standard affine polynomial along a morphism over projective space
is its original evaluation on the composite embedding. -/
theorem pointBase_chartPresentation_comp {k : Type u} [Field k] {n : ℕ} {X Y : Scheme.{u}}
    (f : X ⟶ Y) (j : Y ⟶ Proj (polyGrading k n)) (i : Fin (n+1))
    (p : MvPolynomial (Fin n) k) :
    (f.app (subschemeChart j i)) (chartPresentation j i p) = chartPresentation (f ≫ j) i p := by
  rfl

/-- On a presentation over the very same polynomial projective space, the
marked evaluation has kernel the actual image point and retains all the
original polynomial coordinates. -/
theorem pointBase_image_chart_evaluation {k : Type u} [Field k] {n : ℕ} {X Y : Scheme.{u}}
    (f : X ⟶ Y) (j : Y ⟶ Proj (polyGrading k n))
    [IsClosedImmersion j] [IsClosedImmersion (f ≫ j)]
    (i : Fin (n+1)) (x : X) (hx : x ∈ subschemeChart (f ≫ j) i)
    (v : Fin n → k) :
    let V := subschemeChart j i
    let U := subschemeChart (f ≫ j) i
    letI := ((chartPresentation j i).comp MvPolynomial.C).toAlgebra
    letI := ((chartPresentation (f ≫ j) i).comp MvPolynomial.C).toAlgebra
    ∀ a : Γ(X,U) →ₐ[k] k,
      RingHom.ker a = ((isAffineOpen_subschemeChart (f ≫ j) i).primeIdealOf ⟨x,hx⟩).asIdeal →
      (∀ p, a (chartPresentation (f ≫ j) i p) = MvPolynomial.aeval v p) →
      ∃ b : Γ(Y,V) →ₐ[k] k,
        RingHom.ker b = ((isAffineOpen_subschemeChart j i).primeIdealOf ⟨f x,hx⟩).asIdeal ∧
        ∀ p, b (chartPresentation j i p) = MvPolynomial.aeval v p := by
  intro V U
  letI : Algebra k Γ(Y,V) := ((chartPresentation j i).comp MvPolynomial.C).toAlgebra
  letI : Algebra k Γ(X,U) := ((chartPresentation (f ≫ j) i).comp MvPolynomial.C).toAlgebra
  dsimp only
  intro a point vals
  let r := (f.app V).hom
  let b : Γ(Y,V) →ₐ[k] k := { a.toRingHom.comp r with
    commutes' := fun c => (congrArg a (pointBase_chartPresentation_comp f j i (MvPolynomial.C c))).trans
      (a.commutes c) }
  refine ⟨b,?_,fun p => (congrArg a (pointBase_chartPresentation_comp f j i p)).trans (vals p)⟩
  change (RingHom.ker a).comap r = _
  rw [point]
  change Ideal.comap (f.app V).hom _ = _
  rw [Scheme.Hom.app_eq_appLE]
  exact congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE (f := f)
    V (isAffineOpen_subschemeChart j i) U (isAffineOpen_subschemeChart (f ≫ j) i) le_rfl hx)

end FanoThreefolds.PanelE
