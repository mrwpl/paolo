import FanoThreefolds.NativeGenusBoundConicRows
import FanoThreefolds.NativeGenusBoundTangentCentre

/-! Testing homogeneous equations on the fixed smooth marking conic.
Its first coordinate is nonzero at the generic point, as seen on the
standard affine chart. -/

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic markingConic_integral)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericLine Projection
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {n : ℕ}

noncomputable abbrev standard (k : Type u) [Field k] := equationIdeal 2 2 (markingConic k)

private theorem origin_identities {A : Type u} [CommRing A] (f : A →+* k) (a b c : A)
    (ha : f a = 1) (hb : f b = 0) (hc : f c = 0) :
    f (a*b + b^2 + c^2) = 0 ∧ f (a+b) ≠ 0 := by
  simp [ha,hb,hc]

private theorem origin_values (k : Type u) [Field k] :
    eval (0 : Fin 2 → k) (dehomCoeff k (0 : Fin 3) (markingConic k).val) = 0 ∧
    eval (0 : Fin 2 → k) (dehomCoeff k (0 : Fin 3) (planeA k).val) ≠ 0 := by
  let d : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k := dehomCoeff k (0 : Fin 3)
  let e : MvPolynomial (Fin 2) k →+* k := eval (0 : Fin 2 → k)
  have h₀ : d (X 0) = 1 := dehomCoeff_X_self k (0 : Fin 3)
  have h₁ : d (X 1) = X 0 := dehomCoeff_X_succAbove k (0 : Fin 3) 0
  have h₂ : d (X 2) = X 1 := dehomCoeff_X_succAbove k (0 : Fin 3) 1
  have a : e (d (X 0)) = 1 := (congrArg e h₀).trans e.map_one
  have b : e (d (X 1)) = 0 := (congrArg e h₁).trans
    (MvPolynomial.eval_X (f := (0 : Fin 2 → k)) 0)
  have c : e (d (X 2)) = 0 := (congrArg e h₂).trans
    (MvPolynomial.eval_X (f := (0 : Fin 2 → k)) 1)
  exact origin_identities (e.comp d) (X 0) (X 1) (X 2) a b c

set_option maxHeartbeats 500000 in
theorem not_zero_at_origin (L : One k 2)
    (nz : eval (0 : Fin 2 → k) (dehomCoeff k (0 : Fin 3) L.val) ≠ 0) :
    ¬ equationIdeal 2 1 L ≤ standard k := by
  intro le
  let U : (AlgebraicGeometry.Proj (polyGrading k 2)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 2) (X 0),isAffineOpen_basicOpen_X (R := k) (0 : Fin 3)⟩
  let e := sectionsChartEquiv k (0 : Fin 3)
  let d := dehomCoeff k (0 : Fin 3)
  have sub : Ideal.span {e (d L.val)} ≤ Ideal.span {e (d (markingConic k).val)} :=
    (equationIdeal_chart 0 L).ge.trans ((Scheme.IdealSheafData.le_def.mp le U).trans
      (equationIdeal_chart 0 (markingConic k)).le)
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (sub (Ideal.mem_span_singleton_self _))
  have eq := congrArg e.symm hz
  rw [map_mul,e.symm_apply_apply,e.symm_apply_apply] at eq
  have zero : eval (0 : Fin 2 → k) (d (markingConic k).val) = 0 := (origin_values k).1
  apply nz
  change eval (0 : Fin 2 → k) (d L.val) = 0
  rw [eq,map_mul,zero,zero_mul]

theorem nonvanishing_planeA (k : Type u) [Field k] :
    ¬ equationIdeal 2 1 (planeA k) ≤ standard k :=
  not_zero_at_origin (planeA k) (origin_values k).2

theorem standard_chart [CharZero k] :
    Nonempty (subschemeChart (standard k).subschemeι (0 : Fin 3)) := by
  letI : IsIntegral (standard k).subscheme := markingConic_integral k
  let i := (standard k).subschemeι
  refine ⟨⟨genericPoint (standard k).subscheme,?_⟩⟩
  let L := variableForm k 2 0
  change L.val ∉ (i (genericPoint (standard k).subscheme)).asHomogeneousIdeal
  intro mem
  refine not_zero_at_origin L ?_ ((equation_of_generic i 1 L mem).trans (standard k).ker_subschemeι.le)
  change eval (0 : Fin 2 → k) (dehomCoeff k (0 : Fin 3) (X 0)) ≠ 0
  rw [dehomCoeff_X_self,map_one]
  exact one_ne_zero

private theorem on_plane {K : Type u} [Field K] [Algebra k K]
    (e : MvPolynomial (Fin 3) k →ₐ[k] K)
    (nz : e (planeA k).val ≠ 0) (zero : e (markingConic k).val = 0)
    (x y z : Fin (n+1) → k) {d : ℕ} (G : polyGrading k n d)
    (hit : aeval (binary x y z) G.val = 0) :
    e (restrictForm (planeRows x y z) G).val = 0 := by
  let A := e (planeA k).val
  let B := e (planeB k).val
  let D := e (planeC k).val
  let t := B / A
  have relation : B^2 = A * D := by
    rw [← standard_eq,map_sub,map_mul,map_pow] at zero
    exact sub_eq_zero.mp zero
  have firstCoeff : A*t = B := mul_div_cancel₀ B nz
  have secondCoeff : A*t^2 = D := by
    apply mul_left_cancel₀ nz
    change A * (A*t^2) = A*D
    calc
      _ = (A*t)^2 := by ring
      _ = _ := by rw [firstCoeff,relation]
  let ev : Polynomial k →ₐ[k] K := Polynomial.aeval t
  have coords (i) : e (planeRows x y z i).val = A * ev (binary x y z i) := by
    rw [planeRows_val,map_add,map_add,map_mul,map_mul,map_mul]
    have scalar (r : k) : e (C r) = algebraMap k K r := e.commutes r
    rw [scalar,scalar,scalar]
    change A * _ + (B * _ + D * _) = A * Polynomial.aeval t (binary x y z i)
    simp only [binary,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    rw [mul_add,mul_add,← mul_assoc A t,← mul_assoc A (t^2),firstCoeff,secondCoeff,add_assoc]
  have van : aeval (fun i => ev (binary x y z i)) G.val = 0 :=
    (comp_aeval_apply _ ev _).symm.trans ((congrArg ev hit).trans (map_zero _))
  change e (aeval (fun i => (planeRows x y z i).val) G.val) = 0
  rw [comp_aeval_apply,funext coords]
  exact (Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
    (algebraMap k K) (fun i => ev (binary x y z i)) A G.property).trans
    ((congrArg (A^d * ·) van).trans (mul_zero _))

set_option maxHeartbeats 500000 in
/-- A homogeneous polynomial identity on the quadratic parametrization
is a scheme-theoretic vanishing on the entire standard conic. -/
theorem standard_vanishing [CharZero k] (x y z : Fin (n+1) → k)
    {d : ℕ} (G : polyGrading k n d) (hit : aeval (binary x y z) G.val = 0) :
    equationIdeal 2 d (restrictForm (planeRows x y z) G) ≤ standard k := by
  let T := standard k
  let i := T.subschemeι
  let a : Fin 3 := 0
  letI : IsIntegral T.subscheme := markingConic_integral k
  letI : Nonempty (subschemeChart i a) := standard_chart
  let R := chart i a
  letI := chartAlgebra i a
  let K := FractionRing R
  let φ := IsScalarTower.toAlgHom k R K
  have inj : Function.Injective φ := IsFractionRing.injective R K
  let q : MvPolynomial (Fin 3) k →ₐ[k] R :=
    { normalized i a with commutes' := normalized_C i a }
  let e := φ.comp q
  have test {r : ℕ} (L : polyGrading k 2 r) :
      equationIdeal 2 r L ≤ T ↔ e L.val = 0 := by
    have eq : i.ker = T := T.ker_subschemeι
    have h : equationIdeal 2 r L ≤ i.ker ↔ normalized i a L.val = 0 :=
      QuadricNet.equationIdeal_le_iff_chart i a L
    rw [eq] at h
    exact h.trans (map_eq_zero_iff φ inj).symm
  have nz : e (planeA k).val ≠ 0 :=
    fun z => nonvanishing_planeA k ((test _).mpr z)
  have zero : e (markingConic k).val = 0 := (test (markingConic k)).mp le_rfl
  exact (test _).mpr (on_plane e nz zero x y z G hit)

theorem standard_image_vanishing [CharZero k] (x y z : Fin (n+1) → k)
    (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
    {d : ℕ} (G : polyGrading k n d) (hit : aeval (binary x y z) G.val = 0) :
    PanelG.RegularCut.equationIdeal G ≤
      ((standard k).subschemeι ≫ embedding (planeRows x y z) span).ker := by
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι]
  apply Scheme.IdealSheafData.le_map_iff_comap_le.mpr
  exact (equation_comap (planeRows x y z) span G).le.trans (standard_vanishing x y z G hit)

end FanoThreefolds.PanelE.GenusBound.Conic
