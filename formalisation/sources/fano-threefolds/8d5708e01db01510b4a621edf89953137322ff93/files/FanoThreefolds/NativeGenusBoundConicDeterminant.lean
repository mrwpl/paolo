import FanoThreefolds.NativeGenusBoundConicAtlas
import FanoThreefolds.NativeGenusBoundConicDirections
import FanoThreefolds.NativeGenusBoundMovingConic
import Mathlib.Tactic.LinearCombination

/-! A rank-three quadratic parametrization through the generic point of
an anticanonically embedded threefold cannot have its second marked point
in a locus of dimension at most one. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.GenericConic
open GenericLine Conic Projection LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} {Y : Scheme.{u}} {a : Fin (n+1)} {x y z : Fin (n+1) → K}

section Parameters
open Polynomial

def values (T : lineField K) (x y z : Fin (n+1) → K) (i : Fin (n+1)) : lineField K :=
  aeval T (binary x y z i)

private theorem origin (T : lineField K) (x y z : Fin (n+1) → K) (i : Fin (n+1)) :
    Value T 0 (values T x y z i) (x i) := by
  have q : aeval (0 : K) (binary x y z i) = x i := by simp [binary]
  simpa only [values,q] using Value.poly T (0 : K) (binary x y z i)

private theorem reversed (T : lineField K) (nz : T ≠ 0)
    (x y z : Fin (n+1) → K) (i : Fin (n+1)) :
    values T x y z i = T^2 * values T⁻¹ z y x i := by
  simp only [values,binary,map_add,map_mul,map_pow,aeval_C,aeval_X]
  field_simp
  <;> ring

theorem no_common_root (xa : x a = 1) (rank : ∃ i l, minor a i l x y z ≠ 0) (t : K) :
    ∃ b, aeval t (binary x y z b) ≠ 0 := by
  by_contra! all
  obtain ⟨i,l,nz⟩ := rank
  have h (b) : x b + t * y b + t^2 * z b = 0 := by
    have e := all b
    simp only [binary,map_add,map_mul,aeval_C,aeval_X,map_pow] at e
    exact e
  have nt : t ≠ 0 := by
    intro eq
    have e := h a
    simp [eq,xa] at e
  apply mul_ne_zero nt nz
  unfold minor
  have m : 1 + t * y a + t^2 * z a = 0 := by rw [← xa]; exact h a
  linear_combination (z l-z a*x l) * (h i) - (z i-z a*x i) * (h l) +
    (x l*(z i-z a*x i) - x i*(z l-z a*x l)) * m

theorem nonzero_last (rank : ∃ i l, minor a i l x y z ≠ 0) : ∃ b, z b ≠ 0 := by
  by_contra! all
  obtain ⟨i,l,nz⟩ := rank
  exact nz (by simp [minor,all])

private theorem slope (rank : ∃ i l, minor a i l x y z ≠ 0) :
    ∃ i, y i - x i * y a ≠ 0 := by
  by_contra! all
  obtain ⟨i,l,nz⟩ := rank
  apply nz
  rw [minor,mul_comm (y a) (x i),mul_comm (y a) (x l),all,all,zero_mul,zero_mul,sub_zero]

private theorem slope_value {T : lineField K} (tr : Transcendental K T)
    (xa : x a = 1) (i : Fin (n+1)) (z : Fin (n+1) → K)
    (d : Derivation k (lineField K) (lineField K))
    (v : ∀ p : K[X], d (aeval T p) = aeval T (vertical k p)) :
    Value T 0 (d (values T x y z i / values T x y z a)) (y i - x i * y a) := by
  let p := values T x y z
  have original (r) : Value T 0 (p r) (x r) := origin T x y z r
  have mark : Value T (0 : K) (p a) (1 : K) := xa ▸ original a
  have live := mark.ne_zero tr one_ne_zero
  have deriv (r) : Value T 0 (d (p r)) (y r) := by
    have h : aeval (0 : K) (vertical k (binary x y z r)) = y r := by
      simp [binary,pow_two,smul_eq_mul]
    change Value T 0 (d (aeval T (binary x y z r))) (y r)
    rw [v]
    simpa only [h] using Value.poly T 0 (vertical k (binary x y z r))
  let r := p i / p a
  have val : Value T 0 r (x i) := by simpa only [r,div_one] using (original i).div mark tr one_ne_zero
  have eq : d (p i) = r * d (p a) + p a * d r := by
    have h := d.leibniz r (p a)
    rw [show r * p a = p i from div_mul_cancel₀ _ live,smul_eq_mul,smul_eq_mul] at h
    exact h
  have h := ((deriv i).sub (val.mul (deriv a))).div mark tr one_ne_zero
  rw [eq,add_sub_cancel_left,mul_comm,mul_div_cancel_right₀ _ live,div_one] at h
  exact h

end Parameters

variable (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]

private theorem fraction_specialization (a : Fin (n+1)) (T : lineField K) (tr : Transcendental K T)
    (t : K) (w : Fin (n+1) → lineField K) (c : Fin (n+1) → K)
    (each : ∀ i, Value T t (w i) (c i)) (nz : c a ≠ 0) :
    letI := chartAlgebra j a
    ∀ τ : chart j a →ₐ[k] lineField K, (∀ i, τ (coordRatio j a i) = w i / w a) →
      ∃ ψ : chart j a →ₐ[k] K, (∀ i, ψ (coordRatio j a i) = c i / c a) ∧
        ∀ r, Value T t (τ r) (ψ r) := by
  letI := chartAlgebra j a
  intro τ acts
  have val (i) : Value T t (τ (coordRatio j a i)) (c i / c a) := by
    rw [acts]
    exact (each i).div (each a) tr nz
  obtain ⟨ψ,spec⟩ := chart_specialization j a T tr t τ (fun i => ⟨_,val i⟩)
  exact ⟨ψ,fun i => (spec _).unique (val i) tr,spec⟩

open MvPolynomial in
set_option maxHeartbeats 450000 in
private theorem conic_map [IsIntegral Y]
    (a : Fin (n+1)) [Nonempty (subschemeChart j a)] (x y z : Fin (n+1) → K)
    (T : lineField K) (onY : LiesOn (equations j) x y z)
    (nz : values T x y z a ≠ 0) :
    letI := chartAlgebra j a
    ∃ τ : chart j a →ₐ[k] lineField K, ∀ i,
      τ (coordRatio j a i) = values T x y z i / values T x y z a := by
  letI := chartAlgebra j a
  let p := values T x y z
  let w := fun i => (p a)⁻¹ * p i
  have eqs (G) (mem : G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal) : aeval w G = 0 := by
    rw [← sum_homogeneousComponent G,map_sum]
    apply Finset.sum_eq_zero
    intro d _
    let H : polyGrading k n d := ⟨homogeneousComponent d G,homogeneousComponent_mem d G⟩
    have van : H.val ∈ (j (genericPoint Y)).asHomogeneousIdeal :=
      homogeneousComponent_mem_of_mem (j (genericPoint Y)).asHomogeneousIdeal.isHomogeneous mem d
    let f := (Polynomial.aeval T : Polynomial K →ₐ[K] lineField K).restrictScalars k
    have hit : aeval p H.val = 0 := by
      have eq := comp_aeval_apply (binary x y z) f H.val
      rw [onY _ (equation_mem j H (equation_of_generic j _ H van)),map_zero] at eq
      exact eq.symm
    change aeval w H.val = 0
    exact (Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
      (algebraMap k (lineField K)) p (p a)⁻¹ H.property).trans
        ((congrArg ((p a)⁻¹^d * ·) hit).trans (mul_zero _))
  obtain ⟨φ,eq⟩ := chart_evaluation j a w (inv_mul_cancel₀ nz) eqs
  let τ : chart j a →ₐ[k] lineField K := {
    φ with
    commutes' := fun c => (congrArg φ (normalized_C j a c)).symm.trans
      ((eq _).trans (aeval_C w c)) }
  refine ⟨τ,fun i => ?_⟩
  exact ((eq (X i)).trans (aeval_X _ i)).trans (by rw [div_eq_mul_inv,mul_comm])

private theorem start_values (a : Fin (n+1)) (x y z : Fin (n+1) → K) (xa : x a = 1)
    (T : lineField K) (tr : Transcendental K T) :
    letI := chartAlgebra j a
    ∀ (ρ : chart j a →ₐ[k] K) (τ : chart j a →ₐ[k] lineField K),
      (∀ i, ρ (coordRatio j a i) = x i) →
      (∀ i, τ (coordRatio j a i) = values T x y z i / values T x y z a) →
      ∀ r, Value T 0 (τ r) (ρ r) := by
  letI := chartAlgebra j a
  intro ρ τ acts ratios r
  obtain ⟨ψ,eq,spec⟩ := fraction_specialization j a T tr 0 (values T x y z) x
    (origin T x y z) (by rw [xa]; exact one_ne_zero) τ ratios
  have same : ψ.toRingHom = ρ.toRingHom := by
    apply chart_ext j a
    · intro c
      rw [normalized_C]
      exact (ψ.commutes c).trans (ρ.commutes c).symm
    · intro i
      change ψ (coordRatio j a i) = ρ (coordRatio j a i)
      rw [eq,acts,xa,div_one]
  have e : ψ r = ρ r := RingHom.congr_fun same r
  rw [← e]
  exact spec r

variable {D E : Derivation k K K} {δ : Fin 3 → Derivation k (lineField K) (lineField K)}
  {T P : lineField K}

private theorem finite_regular (tr : Transcendental K T) (ops : ChartDerivatives T D E δ)
    (xa : x a = 1) (rank : ∃ i l, minor a i l x y z ≠ 0)
    (atlas : HasCoefficient j (values T x y z) δ P) (t : K) : ∃ c, Value T t P c := by
  let v := fun i => Polynomial.aeval t (binary x y z i)
  have h (i) : Value T t (values T x y z i) (v i) := Value.poly _ _ _
  obtain ⟨b,nz⟩ := no_common_root xa rank t
  letI := chartAlgebra j b
  obtain ⟨τ,F,p,ratios,hf,hp,eq⟩ := atlas b ((h b).ne_zero tr nz)
  obtain ⟨ψ,_,spec⟩ := fraction_specialization j b T tr t (values T x y z) v h nz τ ratios
  obtain ⟨c,hc⟩ := hp.regular hf.2 tr ops t ψ spec
  rw [eq]
  exact ⟨_,(h b).mul hc⟩

/-- The ratio substitution at infinity has the same coordinates with
the first and last columns interchanged. The Jacobian changes by the
inverse factor, up to sign. -/
private theorem end_dimension [IsAlgClosed K] [CharZero k]
    (tr : Transcendental K T)
    (ops : ChartDerivatives T D E δ)
    (rev : ChartDerivatives T⁻¹ D E (reciprocalDirections T δ))
    (xa : x a = 1) (rank : ∃ i l, minor a i l x y z ≠ 0)
    (atlas : HasCoefficient j (values T x y z) δ P) (live : P ≠ 0)
    (b : Fin (n+1)) (nz : z b ≠ 0) :
    letI := chartAlgebra j b
    ∃ ψ : chart j b →ₐ[k] K, (∀ i, ψ (coordRatio j b i) = z i / z b) ∧
      1 < ringKrullDim (chart j b ⧸ RingHom.ker ψ) := by
  letI := chartAlgebra j b
  letI : Algebra.FiniteType k (chart j b) := chart_finite j b
  have ti : Transcendental K T⁻¹ := fun h => tr (IsAlgebraic.inv_iff.mp h)
  have h := origin T⁻¹ z y x
  have nonzero : values T x y z b ≠ 0 := by
    rw [reversed T tr.ne_zero]
    exact mul_ne_zero (pow_ne_zero _ tr.ne_zero) ((h b).ne_zero ti nz)
  obtain ⟨τ,F,p,ratios,hf,hp,eq⟩ := atlas b nonzero
  have other (i) : τ (coordRatio j b i) = values T⁻¹ z y x i / values T⁻¹ z y x b := by
    rw [ratios,reversed T tr.ne_zero x y z i,reversed T tr.ne_zero x y z b,
      mul_div_mul_left _ _ (pow_ne_zero 2 tr.ne_zero)]
  obtain ⟨ψ,coords,spec⟩ := fraction_specialization j b T⁻¹ ti 0 (values T⁻¹ z y x) z h nz τ other
  refine ⟨ψ,coords,?_⟩
  by_contra! small
  have bad := (hp.reciprocal T).vanishes_at_origin hf.2 ti rev ψ spec (dependent_of_kernel ψ small)
  have zero : Value T⁻¹ (0 : K) P 0 := by
    have fact : P = -(values T⁻¹ z y x b * (-(T^2) * p)) := by
      rw [eq,reversed T tr.ne_zero]
      ring
    rw [fact]
    simpa only [mul_zero,neg_zero] using ((h b).mul bad).neg
  exact live (vanishes tr (finite_regular j tr ops xa rank atlas) zero)

set_option maxHeartbeats 600000 in
/-- A marked conic whose first mark is generic cannot end on a locus
of dimension zero or one. The coefficient field can be an arbitrary
algebraically closed extension in the same universe. -/
theorem endpoint_dimension [IsAlgClosed K] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (comp : CompletePolarization s j)
    (a : Fin (n+1)) (x y z : Fin (n+1) → K) (xa : x a = 1)
    (rank : ∃ i l, minor a i l x y z ≠ 0) (onY : LiesOn (equations j) x y z) :
    letI := chartAlgebra j a
    ∀ ρ : chart j a →ₐ[k] K, Function.Injective ρ → (∀ i, ρ (coordRatio j a i) = x i) →
      ∀ b : Fin (n+1), z b ≠ 0 →
      letI := chartAlgebra j b
      ∃ ψ : chart j b →ₐ[k] K, (∀ i, ψ (coordRatio j b i) = z i / z b) ∧
        1 < ringKrullDim (chart j b ⧸ RingHom.ker ψ) := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  letI : Algebra.FiniteType k (chart j a) := chart_finite j a
  intro ρ inj acts b nz
  let T := parameter K
  have tr : Transcendental K T := transcendental_fraction K
  have pivot : values T x y z a ≠ 0 :=
    (origin T x y z a).ne_zero tr (by rw [xa]; exact one_ne_zero)
  obtain ⟨τ,ratios⟩ := conic_map j a x y z T onY pivot
  have spec := start_values j a x y z xa T tr ρ τ acts ratios
  obtain ⟨i,ne⟩ := slope rank
  let t := coordRatio j a i
  have jet (d : Derivation k (lineField K) (lineField K))
      (h : ∀ p : Polynomial K, d (Polynomial.aeval T p) = Polynomial.aeval T (vertical k p)) :
      Value T 0 (d (τ t)) (y i - x i * y a) := by
    unfold t
    rw [ratios]
    exact slope_value tr xa i z d h
  have trans : Transcendental k t := by
    intro alg
    obtain ⟨V,v,_⟩ := chart_derivatives (0 : Derivation k K K) 0
    exact (jet (V 0) v.1).ne_zero tr ne
      (algebraic_constant (algebraMap k (lineField K)).injective (V 0) (alg.algHom τ))
  obtain ⟨u,v,D,E,dt,et,du,eu,dv,ev⟩ := transverse (dimension_of_projective_chart j a dim) ρ inj t trans
  obtain ⟨δ,ops,rev⟩ := chart_derivatives D E
  obtain ⟨F,p,hp,atlas⟩ := coefficient_atlas j a s dim comp (values T x y z) pivot δ τ ratios
  have live := hp.nonzero_at_mark tr ops ρ spec t u v _ ne (jet _ ops.1) dt et du eu dv ev
  exact end_dimension j tr ops rev xa rank atlas (mul_ne_zero pivot live) b nz

end
end FanoThreefolds.PanelE.GenusBound.GenericConic
