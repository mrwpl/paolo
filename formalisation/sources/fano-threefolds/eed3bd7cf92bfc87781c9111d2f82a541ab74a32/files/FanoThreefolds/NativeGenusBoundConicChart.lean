import FanoThreefolds.NativeGenusBoundTangentCentre
import FanoThreefolds.NativeGenusBoundSectionCost

/-! Recover the affine span of an embedded integral curve of degree two
at a specified original-field mark. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial Module
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericLine Projection LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}

private theorem centered_rank {R : Type u} [CommRing R] [Algebra k R]
    (ρ : R →ₐ[k] k) (U : Submodule k R) [Module.Finite k U] (low : finrank k U ≤ 3)
    (c : Fin (n+1) → R) (hc : ∀ i, c i ∈ U) (one : (1 : R) ∈ U) :
    finrank k (Submodule.span k (Set.range (fun i => c i - algebraMap k R (ρ (c i))))) ≤ 2 := by
  let t : U →ₗ[k] k := ρ.toLinearMap.comp U.subtype
  have scalar (r : k) : algebraMap k R r ∈ U := by
    simpa only [Algebra.smul_def,mul_one] using U.smul_mem r one
  have onto : Function.Surjective t := fun r => ⟨⟨_,scalar r⟩,ρ.commutes r⟩
  have rank := t.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self] at rank
  let f : LinearMap.ker t →ₗ[k] R := U.subtype.comp (LinearMap.ker t).subtype
  have contain : Submodule.span k (Set.range (fun i => c i - algebraMap k R (ρ (c i)))) ≤
      LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let u : U := ⟨_,U.sub_mem (hc i) (scalar (ρ (c i)))⟩
    have hu : t u = 0 := by
      change ρ (c i - algebraMap k R (ρ (c i))) = 0
      rw [map_sub,ρ.commutes]
      exact sub_self _
    exact ⟨⟨u,hu⟩,rfl⟩
  exact ((Submodule.finrank_mono contain).trans f.finrank_range_le).trans (by omega)

variable [IsIntegral Y] (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
  [IsClosedImmersion j] (a : Fin (n+1)) [Nonempty (subschemeChart j a)]

theorem mark_evaluation (x : Fin (n+1) → k) (xa : x a = 1)
    (p : Y) (rep : presents k (j p) x) :
    letI := chartAlgebra j a
    ∃ ρ : chart j a →ₐ[k] k, ∀ i, ρ (coordRatio j a i) = x i := by
  letI := chartAlgebra j a
  have zero (G) (hG : G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal) :
      aeval x G = 0 := by
    rw [← sum_homogeneousComponent G,map_sum]
    apply Finset.sum_eq_zero
    intro d _
    let F : polyGrading k n d := ⟨homogeneousComponent d G,homogeneousComponent_mem d G⟩
    have hf : F.val ∈ (j (genericPoint Y)).asHomogeneousIdeal :=
      homogeneousComponent_mem_of_mem (j (genericPoint Y)).asHomogeneousIdeal.isHomogeneous hG d
    let P (e : ℕ) : Prop := ∀ T : polyGrading k n e,
      PanelG.RegularCut.equationIdeal T ≤ j.ker → ∀ y : Y, T.val ∈ (j y).asHomogeneousIdeal
    have mem : P d := Eq.mp (congrArg P (Nat.mul_one d))
      (show P (d * 1) from mem_imagePrime_of_equation j d)
    exact (rep d F).mpr (mem F (equation_of_generic j d F hf) p)
  obtain ⟨φ,hφ⟩ := chart_evaluation j a x xa zero
  have scalar (r : k) : φ (algebraMap k (chart j a) r) = algebraMap k k r :=
    (congrArg φ (normalized_C j a r).symm).trans ((hφ (C r)).trans (aeval_C _ _))
  exact ⟨{ φ with commutes' := scalar },fun i =>
    (congrArg φ (normalized_X j a i).symm).trans ((hφ (MvPolynomial.X i)).trans (aeval_X _ _))⟩

theorem curve_chart_dimension (dim : topologicalKrullDim Y = 1) :
    ringKrullDim (chart j a) = 1 := by
  let U := subschemeChart j a
  let aff := isAffineOpen_subschemeChart j a
  obtain ⟨y⟩ := ‹Nonempty (subschemeChart j a)›
  have dU := topologicalKrullDim_eq_of_isOpen k Y (j ≫ projToSpecCoeff k n)
    (U : Set Y) U.isOpen ⟨y.val,y.property⟩
  have dA : topologicalKrullDim (U : Set Y) = ringKrullDim Γ(Y,U) := by
    calc
      topologicalKrullDim (U : Set Y) = topologicalKrullDim (Spec Γ(Y,U)) :=
        IsHomeomorph.topologicalKrullDim_eq _ aff.isoSpec.hom.homeomorph.isHomeomorph
      _ = ringKrullDim Γ(Y,U) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  exact (dU.trans dA).symm.trans dim

theorem varying_coordinate (dim : topologicalKrullDim Y = 1) (x : Fin (n+1) → k) :
    letI := chartAlgebra j a
    ∃ i, coordRatio j a i - algebraMap k (chart j a) (x i) ≠ 0 := by
  letI := chartAlgebra j a
  by_contra! bad
  have eq : aeval (R := k) (coordRatio j a) =
      (Algebra.ofId k (chart j a)).comp (aeval x) := by
    ext i
    rw [aeval_X,AlgHom.comp_apply,aeval_X]
    exact sub_eq_zero.mp (bad i)
  have onto : Function.Surjective (algebraMap k (chart j a)) := by
    intro z
    obtain ⟨F,rfl⟩ := normalized_surjective j a z
    exact ⟨aeval x F, (DFunLike.congr_fun eq F).symm.trans (evaluate_ratios j a F)⟩
  have le := ringKrullDim_le_of_surjective _ onto
  rw [curve_chart_dimension j a dim,ringKrullDim_eq_zero_of_field] at le
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) le

set_option maxHeartbeats 450000 in
/-- At the affine mark, all normalized coordinate differences lie in a
two-dimensional subspace, without any smoothness requirement on the curve. -/
theorem chart_rank [IsAlgClosed k] (dim : topologicalKrullDim Y = 1)
    (deg : invertibleCurveDegree k (j ≫ projToSpecCoeff k n) dim.le
      (PanelG.RegularCut.cutTwist j 1) = 2)
    (x : Fin (n+1) → k) (xa : x a = 1) (p : Y) (rep : presents k (j p) x) :
    letI := chartAlgebra j a
    finrank k (Submodule.span k (Set.range (fun i =>
      coordRatio j a i - algebraMap k (chart j a) (x i)))) ≤ 2 := by
  letI := chartAlgebra j a
  let s := j ≫ projToSpecCoeff k n
  let L : Y.Modules := PanelG.RegularCut.cutTwist j 1
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.RegularCut.cutTwistInvertible j _
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s L
  letI : Module.Finite k (globalSectionsOverField k s L) := recognitionSectionsFinite s L
  letI : Module.Finite k (polyGrading k n 1) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin (n+1)) k 1)
  let f : polyGrading k n 1 →ₗ[k] globalSectionsOverField k s L := restrictForms j 1
  let g : polyGrading k n 1 →ₗ[k] chart j a :=
    (aeval (R := k) (coordRatio j a)).toLinearMap.comp (polyGrading k n 1).subtype
  have same : LinearMap.ker f = LinearMap.ker g := by
    ext F
    change restrictForms j 1 F = 0 ↔ aeval (coordRatio j a) F.val = 0
    rw [← equationIdeal_le_iff,evaluate_ratios]
    exact QuadricNet.equationIdeal_le_iff_chart j a F
  have low : finrank k (globalSectionsOverField k s L) ≤ 3 := by
    have degree : invertibleCurveDegree k s dim.le L = 2 := deg
    have b := Flag.curve_bound s dim L (by rw [degree]; decide)
    rw [degree] at b
    rw [finrank_globalSectionsOverField k s L]
    omega
  have bound : finrank k (LinearMap.range g) ≤ 3 := by
    have rank := f.finrank_range_add_finrank_ker
    rw [same,← g.finrank_range_add_finrank_ker] at rank
    have eq : finrank k (LinearMap.range f) = finrank k (LinearMap.range g) :=
      Nat.add_right_cancel rank
    exact eq.ge.trans ((LinearMap.range f).finrank_le.trans low)
  have mem (i) : coordRatio j a i ∈ LinearMap.range g :=
    ⟨⟨MvPolynomial.X i,isHomogeneous_X k i⟩,aeval_X (R := k) (coordRatio j a) i⟩
  obtain ⟨ρ,acts⟩ := mark_evaluation j a x xa p rep
  have one := mem a
  rw [normalized_self] at one
  have b := centered_rank ρ (LinearMap.range g) bound (coordRatio j a) mem one
  have ex : x = (fun i => ρ (coordRatio j a i)) := funext fun i => (acts i).symm
  rw [ex]
  exact b

end FanoThreefolds.PanelE.GenusBound.Conic
