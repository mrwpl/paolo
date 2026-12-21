import FanoThreefolds.NativeGenusSixExistenceConeChart
import FanoThreefolds.NativeGenusSixExistenceDirectionCover
import FanoThreefolds.NativeGenusSevenConstructionChartPresentation
import StacksFrontier.RingTheory.RegularRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-! The complement of the marked point in the projective Plücker cone.
Each successor chart is affine seven-space, with the original vertex
coordinate as the extra variable in the polynomial chart map. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u

namespace FanoThreefolds.PanelE.GenusSixRecognition.ConeGeometry
open GenusSix (coneIdeal coneQuadric)
open GenusSix.Existence (coneChartMap coneChartMap_kernel coneChartMap_surjective coneVarsEquiv)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

private theorem at_origin_iff (x : AlgebraicGeometry.Proj (polyGrading k 10))
    (h : ∀ b : Fin 10, X b.succ ∈ x.asHomogeneousIdeal.toIdeal)
    {d : ℕ} (f : MvPolynomial (Fin 11) k) (hf : f.IsHomogeneous d) :
    f ∈ x.asHomogeneousIdeal.toIdeal ↔ f.coeff (Finsupp.single 0 d) = 0 := by
  classical
  let P := x.asHomogeneousIdeal.toIdeal
  have into : Ideal.span ((X : Fin 11 → MvPolynomial (Fin 11) k) ''
      Set.range (Fin.succ : Fin 10 → Fin 11)) ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact h b
  constructor
  · intro mem
    by_contra hn
    let c := f.coeff (Finsupp.single 0 d)
    let t : MvPolynomial (Fin 11) k := monomial (Finsupp.single 0 d) c
    have ht : t.IsHomogeneous d := isHomogeneous_monomial c (Finsupp.degree_single 0 d)
    have rem := GenusSix.Coordinates.mem_direction_ideal_of_pure_coefficient_zero
      (f - t) (hf.sub ht) (by simp [t, c])
    have term : t ∈ P := by simpa only [sub_sub_cancel] using P.sub_mem mem (into rem)
    have pure : C c * X (0 : Fin 11) ^ d ∈ P := by
      rw [C_mul_X_pow_eq_monomial (s := (0 : Fin 11)) (a := c) (n := d)]
      exact term
    have power : X (0 : Fin 11) ^ d ∈ P :=
      (P.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hn).map (C : k →+* _))).mp pure
    have hp : P.IsPrime := x.isPrime
    have all (i : Fin 11) : X i ∈ P := Fin.cases (hp.mem_of_pow_mem d power) h i
    obtain ⟨i, hi⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X (R := k) (σ := Fin 11) x
    exact hi (all i)
  · exact fun hz => into
      (GenusSix.Coordinates.mem_direction_ideal_of_pure_coefficient_zero f hf hz)

/-- This argument uses homogeneous primes, so it covers nonclosed points too. -/
theorem off_vertex (x : (coneIdeal k).subscheme)
    (hx : (coneIdeal k).subschemeι x ≠ GenusSix.Vertex.point k) :
    ∃ b : Fin 10, x ∈ subschemeChart (coneIdeal k).subschemeι b.succ := by
  classical
  by_contra missing
  let y := (coneIdeal k).subschemeι x
  have h (b : Fin 10) : X b.succ ∈ y.asHomogeneousIdeal.toIdeal := by
    by_contra nb
    exact missing ⟨b, nb⟩
  apply hx
  refine ProjectiveSpectrum.ext (HomogeneousIdeal.ext' ?_)
  intro d f hf
  exact (at_origin_iff y h f (d := d) hf).trans
    (at_origin_iff (GenusSix.Vertex.point k) GenusSix.Coordinates.vertex_direction_mem
      f (d := d) hf).symm

variable (k)

/-- The chart isomorphism uses the entire ideal of the cone, before reduction. -/
noncomputable def directionEquiv (b : Fin 10) :
    MvPolynomial (Fin 7) k ≃+* Γ((coneIdeal k).subscheme,
      subschemeChart (coneIdeal k).subschemeι b.succ) := by
  have ker : RingHom.ker (coneChartMap k b) =
      RingHom.ker (chartPresentation (coneIdeal k).subschemeι b.succ) :=
    (coneChartMap_kernel k b).trans
      (GenusSeven.Spinor.formsChartKernel (fun _ : Fin 5 => 2) (coneQuadric k) b.succ).symm
  exact (renameEquiv k (coneVarsEquiv.{u} b).symm).toRingEquiv.trans
    (((RingHom.quotientKerEquivOfSurjective (f := coneChartMap k b)
      (coneChartMap_surjective k b)).symm.trans (Ideal.quotEquivOfEq ker)).trans
        (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective _ _)))

theorem direction_integral (b : Fin 10) :
    IsIntegral (subschemeChart (coneIdeal k).subschemeι b.succ).toScheme := by
  letI : IsDomain Γ((coneIdeal k).subscheme, subschemeChart (coneIdeal k).subschemeι b.succ) :=
    (directionEquiv k b).symm.toMulEquiv.isDomain _
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (coneIdeal k).subschemeι b.succ).isoSpec.inv

theorem regular_away (x : (coneIdeal k).subscheme)
    (hx : (coneIdeal k).subschemeι x ≠ GenusSix.Vertex.point k) :
    IsRegularLocalRing ((coneIdeal k).subscheme.presheaf.stalk x) ∧
      ringKrullDim ((coneIdeal k).subscheme.presheaf.stalk x) ≤ 7 := by
  obtain ⟨b, hb⟩ := off_vertex x hx
  let Y := (coneIdeal k).subscheme
  let U : Y.affineOpens := ⟨subschemeChart (coneIdeal k).subschemeι b.succ,
    isAffineOpen_subschemeChart _ _⟩
  letI : IsRegularRing Γ(Y, U.1) := IsRegularRing.of_ringEquiv (directionEquiv k b)
  letI := Y.presheaf.algebra_section_stalk (⟨x, hb⟩ : U.1)
  letI := U.2.isLocalization_stalk ⟨x, hb⟩
  let p := U.2.primeIdealOf ⟨x, hb⟩
  refine ⟨IsRegularRing.isRegularLocalRing_of_isLocalization p.asIdeal
    (Y.presheaf.stalk x), ?_⟩
  calc
    ringKrullDim (Y.presheaf.stalk x) = (p.asIdeal.height : WithBot ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Y.presheaf.stalk x)
    _ ≤ ringKrullDim Γ(Y, U.1) := p.asIdeal.height_le_ringKrullDim_of_isPrime
    _ = ringKrullDim (MvPolynomial (Fin 7) k) := (directionEquiv k b).symm.ringKrullDim
    _ = 7 := by rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial]; norm_num

end FanoThreefolds.PanelE.GenusSixRecognition.ConeGeometry
