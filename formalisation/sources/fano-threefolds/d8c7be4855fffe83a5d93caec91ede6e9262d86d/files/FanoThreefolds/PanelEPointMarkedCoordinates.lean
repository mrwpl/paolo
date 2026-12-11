import FanoThreefolds.PanelEPointProjAtlas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

noncomputable section
namespace FanoThreefolds.PanelE

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- A maximal ideal in a finite type algebra over an algebraically closed
field is the exact kernel of a rational evaluation. -/
theorem pointBase_rational_evaluation {k : Type u} [Field k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (p : Ideal R) [p.IsMaximal] : ∃ x : R →ₐ[k] k, RingHom.ker x = p := by
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  letI : Module.Finite k (R ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ p)
  let e : (R ⧸ p) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨e.comp (Ideal.Quotient.mkₐ k p), ?_⟩
  ext a
  change e (Ideal.Quotient.mk p a) = 0 ↔ a ∈ p
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Select a standard chart and the actual affine coordinates of the supplied
closed point on an embedded scheme. These finitely many coordinates can be
included with its equations in the small coefficient field. -/
theorem pointBase_closedPoint_standardCoordinates {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} {n : ℕ} (j : X ⟶ Proj (polyGrading k n)) [IsClosedImmersion j]
    (x : X) (closed : IsClosed ({x} : Set X)) :
    ∃ (i : Fin (n+1)) (hx : x ∈ subschemeChart j i),
      let U := subschemeChart j i
      let P := chartPresentation j i
      letI : Algebra k Γ(X,U) := (P.comp MvPolynomial.C).toAlgebra
      ∃ (e : Γ(X,U) →ₐ[k] k) (v : Fin n → k),
        RingHom.ker e = ((isAffineOpen_subschemeChart j i).primeIdealOf ⟨x,hx⟩).asIdeal ∧
        ∀ f, e (P f) = MvPolynomial.aeval v f := by
  have union : x ∈ ⨆ i, subschemeChart j i := by rw [iSup_subschemeChart_eq_top]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp union
  refine ⟨i,hi,?_⟩
  let U := subschemeChart j i
  let P := chartPresentation j i
  letI : Algebra k Γ(X,U) := (P.comp MvPolynomial.C).toAlgebra
  let p := ((isAffineOpen_subschemeChart j i).primeIdealOf ⟨x,hi⟩).asIdeal
  letI : p.IsMaximal := (isAffineOpen_subschemeChart j i).primeIdealOf_isMaximal_of_isClosed _ closed
  let ψ : MvPolynomial (Fin n) k →ₐ[k] Γ(X,U) := { P with commutes' := fun _ => rfl }
  letI : Algebra.FiniteType k Γ(X,U) := Algebra.FiniteType.of_surjective ψ (chartPresentation_surjective j i)
  obtain ⟨e,ke⟩ := pointBase_rational_evaluation (k := k) p
  let v : Fin n → k := fun a => (e.comp ψ) (MvPolynomial.X a)
  have eqn : e.comp ψ = MvPolynomial.aeval v := by ext a; simp [v]
  exact ⟨e,v,ke,fun f => DFunLike.congr_fun eqn f⟩

end FanoThreefolds.PanelE
