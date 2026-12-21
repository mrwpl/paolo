import FanoThreefolds.NativeGenusBoundLineAtlas
import FanoThreefolds.NativeGenusBoundTransition

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelE.LowGenus

universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
open Projection
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (a b : Fin (n+1))
    {K : Type v} [Field K] [Algebra k K]

theorem chart_contains_generic [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    (comp : CompletePolarization s j) : genericPoint Y ∈ subschemeChart j a := by
  let F : polyGrading k n 1 := ⟨MvPolynomial.X a,MvPolynomial.isHomogeneous_X k a⟩
  change F.val ∉ (j (genericPoint Y)).asHomogeneousIdeal
  intro h
  exact MvPolynomial.X_ne_zero a
    (congrArg Subtype.val (linear_zero_of_mem_genericPrime j comp.2.2.1 F h))

private theorem restrict_coefficients (s : Y ⟶ Spec (.of k)) {U W : Y.Opens}
    (h : W ≤ U) (r : k) :
    (Y.presheaf.map (homOfLE h).op).hom ((openCoeffHom s U).hom r) =
      (openCoeffHom s W).hom r := by
  have eq : s.appLE ⊤ U le_top ≫ Y.presheaf.map (homOfLE h).op = s.appLE ⊤ W le_top :=
    s.appLE_map le_top (homOfLE h).op
  exact ConcreteCategory.congr_hom eq ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r)

abbrev overlapAlgebra : Algebra k (overlap j a b) :=
  (openCoeffHom (j ≫ projToSpecCoeff k n) (intersectChart j a b)).hom.toAlgebra

def leftAlgebraMap :
    letI := chartAlgebra j a
    letI := overlapAlgebra j a b
    chart j a →ₐ[k] overlap j a b := by
  letI := chartAlgebra j a
  letI := overlapAlgebra j a b
  exact { leftRes j a b with
    commutes' := restrict_coefficients (j ≫ projToSpecCoeff k n)
      (inf_le_left : intersectChart j a b ≤ subschemeChart j a) }

def rightAlgebraMap :
    letI := chartAlgebra j b
    letI := overlapAlgebra j a b
    chart j b →ₐ[k] overlap j a b := by
  letI := chartAlgebra j b
  letI := overlapAlgebra j a b
  exact { rightRes j a b with
    commutes' := restrict_coefficients (j ≫ projToSpecCoeff k n)
      (inf_le_right : intersectChart j a b ≤ subschemeChart j b) }

def chartMap (φ : chart j a →+* K[X])
    (hc : ∀ r : k, φ (normalized j a (MvPolynomial.C r)) = algebraMap k K[X] r) :
    letI := chartAlgebra j a
    chart j a →ₐ[k] K[X] := by
  letI := chartAlgebra j a
  exact { φ with commutes' := fun r => (congrArg φ (normalized_C j a r)).symm.trans (hc r) }

private def overlapMap (χ : overlap j a b →+* lineField K)
    (φ : chart j a →+* K[X])
    (hc : ∀ r : k, φ (normalized j a (MvPolynomial.C r)) = algebraMap k K[X] r)
    (sq : ∀ x, χ (leftRes j a b x) = aeval (parameter K) (φ x)) :
    letI := overlapAlgebra j a b
    overlap j a b →ₐ[k] lineField K := by
  letI := chartAlgebra j a
  letI := overlapAlgebra j a b
  let τ := ((aeval (parameter K) : K[X] →ₐ[K] lineField K).restrictScalars k).comp
    (chartMap j a φ hc)
  refine { χ with commutes' := fun r => ?_ }
  exact (congrArg χ ((leftAlgebraMap j a b).commutes r)).symm.trans
    ((sq (algebraMap k (chart j a) r)).trans (τ.commutes r))

variable [CharZero k] [IsIntegral Y] [IsClosedImmersion j]

set_option maxHeartbeats 600000 in
private theorem exclude_chart_line [IsProjectiveVariety k (j ≫ projToSpecCoeff k n)]
    [Smooth (j ≫ projToSpecCoeff k n)] [Nonempty (subschemeChart j a)]
    (dim : topologicalKrullDim Y = 3)
    (comp : CompletePolarization (j ≫ projToSpecCoeff k n) j)
    (φ : chart j a →+* K[X]) (ψ : chart j b →+* K[X]) (χ : overlap j a b →+* lineField K)
    (hc : ∀ r : k, φ (normalized j a (MvPolynomial.C r)) = algebraMap k K[X] r)
    (hd : ∀ r : k, ψ (normalized j b (MvPolynomial.C r)) = algebraMap k K[X] r)
    (ht : φ (coordRatio j a b) = Polynomial.X) (z : K) (inj : Function.Injective fun r => aeval z (φ r))
    (left : ∀ x, χ (leftRes j a b x) = aeval (parameter K) (φ x))
    (right : ∀ y, χ (rightRes j a b y) = aeval (parameter K)⁻¹ (ψ y)) :
    False := by
  letI := chartAlgebra j a
  letI := chartAlgebra j b
  letI := overlapAlgebra j a b
  letI : Algebra.FiniteType k (chart j a) := chart_finite j a
  obtain ⟨e⟩ := comp.2.1
  obtain ⟨F,G,H,hf,hg,hh,l,r⟩ := volume_coordinates j a b (j ≫ projToSpecCoeff k n) dim e
  refine no_generic_line_of_charts (dimension_of_projective_chart j a dim)
    (chartMap j a φ hc) (chartMap j b ψ hd) (coordRatio j a b) ht z inj
    (leftAlgebraMap j a b) (rightAlgebraMap j a b) (overlapMap j a b χ φ hc left)
    left right F G H hf hg hh ?_ ?_
  · intro x
    exact (congrArg χ (l x)).trans (left _)
  · intro y
    have q : χ (leftRes j a b (coordRatio j a b)) = parameter K :=
      (left _).trans ((congrArg (aeval (parameter K) : K[X] →ₐ[K] lineField K) ht).trans
        (by rw [aeval_X]))
    exact (congrArg (· * χ (H (differentials k (rightRes j a b ∘ y)))) q.symm).trans
      ((map_mul χ _ _).symm.trans ((congrArg χ (r y)).trans (right _)))

/-- A line on the embedded anticanonical threefold cannot pass through
its generic point, even with coordinates in an extension field. -/
theorem no_generic_line (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (comp : CompletePolarization s j)
    (x y : Fin (n+1) → K) (rep : presents k (j (genericPoint Y)) x)
    (ind : x a * y b - x b * y a ≠ 0)
    (line : ∀ G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal,
      MvPolynomial.aeval (lineVariables x y) G = 0) : False := by
  have eq := comp.1
  subst s
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a _ comp⟩⟩
  letI : Nonempty (subschemeChart j b) := ⟨⟨_,chart_contains_generic j b _ comp⟩⟩
  have nz := generic_coordinate_ne_zero _ j comp x rep a
  obtain ⟨c,d,ca,cb,da,db,hrep,hline⟩ := line_frame _ x y rep a b nz ind line
  obtain ⟨φ,ψ,hc,hd,hx,hy,ht,inj⟩ := affine_line_maps j a b c d ca cb da db _ hrep hline
  obtain ⟨χ,l,r⟩ := line_overlap j a b c d φ ψ hc hd hx hy ht
  exact exclude_chart_line j a b dim comp φ ψ χ hc hd ht _ inj l r

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
