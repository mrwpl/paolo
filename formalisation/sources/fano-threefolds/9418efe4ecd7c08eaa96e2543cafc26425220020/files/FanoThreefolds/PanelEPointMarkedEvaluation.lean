import FanoThreefolds.PanelEPointProjAtlasCoefficients
import Mathlib.Topology.JacobsonSpace

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped TensorProduct

noncomputable section
namespace FanoThreefolds.PanelE.PointProjAtlas
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra chartAlgebra

/-- Descend the actual evaluation at a marked point when the chosen affine
coordinates lie in the coefficient field. Vanishing of the defining equations
downstairs follows by injectivity of that field embedding. -/
theorem exists_marked_evaluation_of_coordinates {E : Type u} [Field E]
    {n m : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading E n (d l))
    (K : Type v) [Field K] [Algebra E K] (i : Fin (n+1)) (v : Fin n → E) :
    let G := extendForms d F (algebraMap E K)
    ∀ a : chartSections d G i →ₐ[K] K,
    (∀ f, a (sourcePresentation d G i f) =
      MvPolynomial.aeval ((algebraMap E K) ∘ v) f) →
    ∃ b : chartSections d F i →ₐ[E] E,
      (∀ p, b (sourcePresentation d F i p) = MvPolynomial.aeval v p) ∧
      ∀ x, a (chartCoeffMap d F K i x) = algebraMap E K (b x) := by
  intro G a vals
  let P := MvPolynomial (Fin n) E
  let J := chartEquations d F i
  let φ : P →ₐ[E] E := MvPolynomial.aeval v
  have natural (p : P) :
      a (chartCoeffMap d F K i (sourcePresentation d F i p)) = algebraMap E K (φ p) := by
    rw [chartCoeffMap_presentation,vals]
    change MvPolynomial.eval ((algebraMap E K) ∘ v)
      (MvPolynomial.map (algebraMap E K) p) = algebraMap E K (MvPolynomial.eval v p)
    exact (MvPolynomial.map_eval (algebraMap E K) v p).symm
  have kills (p : P) (hp : p ∈ J) : φ p = 0 := by
    apply (algebraMap E K).injective
    have h : sourcePresentation d F i p = 0 := by
      apply RingHom.mem_ker.mp
      rw [chartPresentation_kernel]
      exact hp
    rw [← natural, h, map_zero, map_zero, map_zero]
  let b := (Ideal.Quotient.liftₐ J φ kills).comp (chartSectionsAlgEquiv d F i).symm.toAlgHom
  have computes (p : P) : b (sourcePresentation d F i p) = φ p := by
    have h := (chartSectionsAlgEquiv d F i).symm_apply_eq.mpr (chartSectionsEquiv_mk d F i p).symm
    change Ideal.Quotient.liftₐ J φ kills
      ((chartSectionsAlgEquiv d F i).symm (sourcePresentation d F i p)) = φ p
    rw [h]
    rfl
  refine ⟨b,computes,?_⟩
  intro x
  obtain ⟨p,hp⟩ := chartPresentation_surjective (quotientInclusion (equationsIdeal d F)) i x
  change sourcePresentation d F i p = x at hp
  rw [← hp,computes]
  exact natural p

/-- A maximal evaluation on this affine open represents a closed point of the
whole scheme if the ambient topological space is Jacobson. In particular it
applies to every finite type scheme over a field. -/
theorem exists_closed_point_of_affine_evaluation {X : Scheme.{u}} [JacobsonSpace X]
    {U : X.Opens} (hU : IsAffineOpen U) {k : Type u} [Field k] [Algebra k Γ(X,U)]
    (e : Γ(X,U) →ₐ[k] k) :
    ∃ (x : X) (hx : x ∈ U), IsClosed ({x} : Set X) ∧
      (hU.primeIdealOf ⟨x,hx⟩).asIdeal = RingHom.ker e := by
  let q : PrimeSpectrum Γ(X,U) := ⟨RingHom.ker e,RingHom.ker_isPrime e⟩
  have maxq : q.asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective e
    (fun c => ⟨algebraMap k Γ(X,U) c,e.commutes c⟩)
  have cq : q ∈ closedPoints (Spec Γ(X,U)) := q.isClosed_singleton_iff_isMaximal.mpr maxq
  let v := hU.fromSpec q
  have hv : v ∈ U := by
    change v ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact ⟨q,rfl⟩
  have cx : v ∈ closedPoints X := by
    change q ∈ hU.fromSpec ⁻¹' closedPoints X
    rw [hU.fromSpec.isOpenEmbedding.preimage_closedPoints]
    exact cq
  have hq : hU.primeIdealOf ⟨v,hv⟩ = q := by
    apply hU.fromSpec.isOpenEmbedding.injective
    exact hU.fromSpec_primeIdealOf ⟨v,hv⟩
  exact ⟨v,hv,cx,congrArg (fun w : PrimeSpectrum Γ(X,U) => w.asIdeal) hq⟩

end FanoThreefolds.PanelE.PointProjAtlas
