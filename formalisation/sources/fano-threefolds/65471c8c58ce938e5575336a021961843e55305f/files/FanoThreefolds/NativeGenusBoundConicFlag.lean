import FanoThreefolds.NativeGenusBoundAvoidingConic

/-! The generic point of a parametrized k-conic and its initial mark
define two nested chart primes. Five sections include two vanishing on
the conic, and a base-free pencil separates its generic point from the mark. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial Module
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelE.PointProjAtlas

universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericConic
open GenericLine Conic LowGenus Projection

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k : Type u} [Field k] {Y : Scheme.{u}} {n : ℕ}
    {V : Type v} [AddCommGroup V] [Module k V]

def valueAt (x : Fin (n+1) → k) : One k n →ₗ[k] k :=
  (aeval x).toLinearMap.comp (polyGrading k n 1).subtype

theorem linear_binary (x y z : Fin (n+1) → k) (L : One k n) :
    aeval (binary x y z) L.val = Polynomial.C (valueAt x L) +
      Polynomial.X * Polynomial.C (valueAt y L) +
      Polynomial.X ^ 2 * Polynomial.C (valueAt z L) := by
  let C : k →ₗ[k] Polynomial k := Algebra.linearMap k (Polynomial k)
  let row := fun w : Fin (n+1) → k => C.comp (valueAt w)
  have h : (aeval (binary x y z)).toLinearMap.comp (polyGrading k n 1).subtype =
      row x + (Polynomial.X : Polynomial k) • row y +
        (Polynomial.X : Polynomial k) ^ 2 • row z := by
    apply (variableBasis k n).ext
    intro i
    rw [variableBasis_apply]
    change aeval (binary x y z) (MvPolynomial.X i) = Polynomial.C (aeval x (MvPolynomial.X i)) +
      Polynomial.X * Polynomial.C (aeval y (MvPolynomial.X i)) +
      Polynomial.X ^ 2 * Polynomial.C (aeval z (MvPolynomial.X i))
    rw [aeval_X,aeval_X,aeval_X,aeval_X] <;> rfl
  exact DFunLike.congr_fun h L

private theorem last_coefficient (x y z : Fin (n+1) → k) (L : One k n) :
    (aeval (binary x y z) L.val).coeff 2 = valueAt z L := by
  rw [linear_binary,mul_comm Polynomial.X,mul_comm (Polynomial.X ^ 2)]
  simp [Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X]

private theorem evaluation (x y z : Fin (n+1) → k) (t : k)
    (F : MvPolynomial (Fin (n+1)) k) :
    Polynomial.aeval t (aeval (binary x y z) F) = aeval (atPoint x y z t) F := by
  rw [comp_aeval_apply,funext (atPoint_eq x y z t)]

private theorem has_root [IsAlgClosed k] (x y z : Fin (n+1) → k) (L : One k n)
    (nz : valueAt z L ≠ 0) : ∃ t, valueAt (atPoint x y z t) L = 0 := by
  let p := aeval (binary x y z) L.val
  have ne : p.degree ≠ 0 := by
    intro eq
    have clearTwo : p.coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (by rw [eq]; norm_num)
    exact nz ((last_coefficient x y z L).symm.trans clearTwo)
  obtain ⟨t,h⟩ := IsAlgClosed.exists_root p ne
  exact ⟨t,(evaluation x y z t L.val).symm.trans (show Polynomial.aeval t p = 0 from h)⟩

theorem mark_difference [IsAlgClosed k] (x y z : Fin (n+1) → k) (L M : One k n)
    (live : aeval x L.val ≠ 0) (miss : Misses L M x y z) :
    ∃ c : k, valueAt x (M - c • L) = 0 ∧ aeval (binary x y z) (M - c • L).val ≠ 0 := by
  let c := valueAt x M / valueAt x L
  let F := M - c • L
  have val (w : Fin (n+1) → k) : valueAt w F = valueAt w M - c * valueAt w L := by
    rw [show F = M - c • L from rfl,map_sub,map_smul,smul_eq_mul]
  refine ⟨c,?_,?_⟩
  · change valueAt x F = 0
    rw [val]
    unfold c
    rw [div_mul_cancel₀ _ (show valueAt x L ≠ 0 from live),sub_self]
  · intro h
    have zero : aeval (binary x y z) F.val = 0 := h
    by_cases nz : valueAt z L = 0
    · have v : valueAt z F = 0 := by
        rw [← last_coefficient x y z,zero,Polynomial.coeff_zero]
      rw [val,nz,mul_zero,sub_zero] at v
      exact miss.1 nz v
    · obtain ⟨t,ht⟩ := has_root x y z L nz
      have v : valueAt (atPoint x y z t) F = 0 :=
        (evaluation x y z t F.val).symm.trans ((congrArg (Polynomial.aeval t) zero).trans (map_zero _))
      rw [val,ht,mul_zero,sub_zero] at v
      exact miss.2 t ht v

theorem two_vanishing (x y z : Fin (n+1) → k) (f : V →ₗ[k] One k n)
    (inj : Function.Injective f) (large : 5 ≤ finrank k V) :
    ∃ r s : V, f r ≠ 0 ∧ f s ∉ Submodule.span k {f r} ∧
      aeval (binary x y z) (f r).val = 0 ∧ aeval (binary x y z) (f s).val = 0 := by
  letI : Module.Finite k V := Module.finite_of_finrank_pos (show 0 < finrank k V by omega)
  let g : V →ₗ[k] (Fin 3 → k) :=
    LinearMap.pi ![(valueAt x).comp f,(valueAt y).comp f,(valueAt z).comp f]
  have small : finrank k (LinearMap.range g) ≤ 3 :=
    (Submodule.finrank_le _).trans_eq (by simp)
  have dims := g.finrank_range_add_finrank_ker
  obtain ⟨v,h⟩ := exists_linearIndependent_of_le_finrank
    (show 2 ≤ finrank k (LinearMap.ker g) by omega)
  let w : Fin 2 → V := (LinearMap.ker g).subtype ∘ v
  have wi : LinearIndependent k w := h.map' (LinearMap.ker g).subtype (LinearMap.ker g).ker_subtype
  have independent : LinearIndependent k (f ∘ w) := wi.map' f (LinearMap.ker_eq_bot.mpr inj)
  have van (i) : aeval (binary x y z) (f (w i)).val = 0 := by
    have hz : g (w i) = 0 := (v i).property
    have hx : valueAt x (f (w i)) = 0 := congrFun hz 0
    have hy : valueAt y (f (w i)) = 0 := congrFun hz 1
    have he : valueAt z (f (w i)) = 0 := congrFun hz 2
    rw [linear_binary,hx,hy,he,map_zero,mul_zero,mul_zero,add_zero,add_zero]
  refine ⟨w 0,w 1,independent.ne_zero 0,?_,van 0,van 1⟩
  intro mem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  apply independent.notMem_span 1
  change f (w 1) ∈ _
  rw [← hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0,by simp,rfl⟩)

set_option maxHeartbeats 550000 in
/-- The kernel of the generic parametrization lies below the prime of
the initial mark. Test membership on every homogeneous representative. -/
theorem conic_prime [IsIntegral Y]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (a : Fin (n+1)) [Nonempty (subschemeChart j a)]
    (x y z : Fin (n+1) → k) (xa : x a = 1) (onY : LiesOn (equations j) x y z) :
    letI := chartAlgebra j a
    ∀ ρ : chart j a →ₐ[k] k, (∀ i, ρ (coordRatio j a i) = x i) →
      ∃ p : Ideal (chart j a), p.IsPrime ∧ p ≤ RingHom.ker ρ ∧
        ∀ d : ℕ, ∀ F : polyGrading k n d, normalized j a F.val ∈ p ↔
          aeval (binary x y z) F.val = 0 := by
  letI := chartAlgebra j a
  intro ρ acts
  let K := lineField k
  let T := parameter k
  let ev : Polynomial k →ₐ[k] K := Polynomial.aeval T
  have inj : Function.Injective ev := transcendental_iff_injective.mp (transcendental_fraction k)
  let b := fun i => ev (binary x y z i)
  have nz : b a ≠ 0 := by
    intro h
    have eq : binary x y z a = 0 := inj (h.trans (map_zero ev).symm)
    have first := congrArg (Polynomial.aeval (0 : k)) eq
    simp [binary,xa] at first
  let w := fun i => (b a)⁻¹ * b i
  have cmp (d : ℕ) (F : polyGrading k n d) :
      aeval w F.val = 0 ↔ aeval (binary x y z) F.val = 0 := by
    have eq : aeval w F.val = (b a)⁻¹ ^ d * ev (aeval (binary x y z) F.val) := by
      rw [comp_aeval_apply]
      exact Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
        (algebraMap k K) b (b a)⁻¹ F.property
    rw [eq,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero nz)),map_eq_zero_iff ev inj]
  have eqs (G) (mem : G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal) : aeval w G = 0 := by
    rw [← sum_homogeneousComponent G,map_sum]
    apply Finset.sum_eq_zero
    intro d _
    let H : polyGrading k n d := ⟨homogeneousComponent d G,homogeneousComponent_mem d G⟩
    have van : H.val ∈ (j (genericPoint Y)).asHomogeneousIdeal :=
      homogeneousComponent_mem_of_mem (j (genericPoint Y)).asHomogeneousIdeal.isHomogeneous mem d
    exact (cmp d H).mpr (onY _ (equation_mem j H (equation_of_generic j _ H van)))
  obtain ⟨φ,hφ⟩ := chart_evaluation j a w (inv_mul_cancel₀ nz) eqs
  let p := RingHom.ker φ
  have test (d : ℕ) (F : polyGrading k n d) : normalized j a F.val ∈ p ↔
      aeval (binary x y z) F.val = 0 := by
    change φ (normalized j a F.val) = 0 ↔ _
    rw [hφ,cmp d F]
  refine ⟨p,RingHom.ker_isPrime _,?_,test⟩
  intro u hu
  obtain ⟨d,F,rfl⟩ := homogeneous_surjective j a u
  apply RingHom.mem_ker.mpr
  rw [← evaluate_ratios,comp_aeval_apply,funext acts]
  have origin : atPoint x y z 0 = x := by funext i; simp [atPoint]
  have atZero := evaluation x y z 0 F.val
  rw [(test d F).mp hu,map_zero,origin] at atZero
  exact atZero.symm

end
end FanoThreefolds.PanelE.GenusBound.GenericConic
