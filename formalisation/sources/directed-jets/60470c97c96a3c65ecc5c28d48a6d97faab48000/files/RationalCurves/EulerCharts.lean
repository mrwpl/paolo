import RationalCurves.FractionDifferentials
import RationalCurves.HomogeneousDescent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Local form of the twisted Euler sequence, then descent of the
coefficients. Coordinate i is the unit on the i-th normalized chart. -/

open MvPolynomial
namespace RationalCurves.Projective
noncomputable section

section Normalization
variable {B R I : Type*} [CommRing B] [CommRing R] [Algebra B R] [Fintype I]

theorem chart_spanning {K J : Type*} [Field K] (y : I → R)
    (φ : MvPolynomial J K →+* R) (surj : Function.Surjective φ)
    (hC : ∀ c, ∃ b, φ (C c) = algebraMap B R b)
    (hX : ∀ j, ∃ a, φ (X j) = y a) (w : Ω[R⁄B]) :
    ∃ b : I → R, ∑ a, b a • KaehlerDifferential.D B R (y a) = w := by
  let d := KaehlerDifferential.D B R
  let M := Submodule.span R (Set.range (fun a => d (y a)))
  have hm : ⊤ ≤ M := by
    rw [← KaehlerDifferential.span_range_derivation B R, Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    obtain ⟨p,rfl⟩ := surj x
    change d (φ p) ∈ M
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨b,hb⟩ := hC c
      rw [hb, d.map_algebraMap]
      exact M.zero_mem
    | add p q hp hq =>
      rw [map_add, map_add]
      exact M.add_mem hp hq
    | mul_X p j hp =>
      obtain ⟨a,ha⟩ := hX j
      rw [map_mul, ha, d.leibniz]
      exact M.add_mem (M.smul_mem _ (Submodule.subset_span ⟨a,rfl⟩)) (M.smul_mem _ hp)
  exact (Submodule.mem_span_range_iff_exists_fun R).mp (hm (show w ∈ (⊤ : Submodule R Ω[R⁄B]) from trivial))

theorem chart_normalize (y : I → R) (i : I) (hi : y i = 1)
    (b : I → R) :
    ∃ c : I → R, (∑ a, c a * y a = 0) ∧
      (∑ a, c a • KaehlerDifferential.D B R (y a)) =
        ∑ a, b a • KaehlerDifferential.D B R (y a) := by
  classical
  let t := ∑ a, b a * y a
  refine ⟨fun a => b a - (if a = i then t else 0), ?_, ?_⟩
  · simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hi, mul_one, t, sub_self]
  · simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hi, Derivation.map_one_eq_zero,
      smul_zero, sub_zero]
end Normalization

section Evaluation
variable {K B R F : Type*} [Field K] [CommRing B] [CommRing R]
    [Algebra B R] [Field F] [Algebra K F]

def evaluateLinear (v : R →+* F) (d : Derivation K F F)
    (hc : ∀ c : B, d (v (algebraMap B R c)) = 0) :
    Ω[R⁄B] →ₛₗ[v] F := by
  letI : Algebra B F := (v.comp (algebraMap B R)).toAlgebra
  letI : Algebra R F := v.toAlgebra
  haveI : IsScalarTower B R F := IsScalarTower.of_algebraMap_eq' rfl
  let D : Derivation B R F := Derivation.mk' {
    toFun := fun x => d (v x)
    map_add' := by intro x y; rw [map_add, map_add]
    map_smul' := by
      intro c x
      change d (v (c • x)) = v (algebraMap B R c) * _
      rw [Algebra.smul_def, map_mul, d.leibniz, hc, smul_zero, add_zero, smul_eq_mul] }
    (by
      intro x y
      change d (v (x * y)) = v x * d (v y) + v y * d (v x)
      rw [map_mul, d.leibniz, smul_eq_mul, smul_eq_mul])
  exact { toFun := D.liftKaehlerDifferential
          map_add' := D.liftKaehlerDifferential.map_add
          map_smul' := fun r s => D.liftKaehlerDifferential.map_smul r s }

theorem evaluateLinear_d (v : R →+* F) (d : Derivation K F F)
    (hc : ∀ c : B, d (v (algebraMap B R c)) = 0) (x : R) :
    evaluateLinear v d hc (KaehlerDifferential.D B R x) = d (v x) := by
  letI : Algebra B F := (v.comp (algebraMap B R)).toAlgebra
  letI : Algebra R F := v.toAlgebra
  haveI : IsScalarTower B R F := IsScalarTower.of_algebraMap_eq' rfl
  unfold evaluateLinear
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl
end Evaluation

section Descent
variable {K I F : Type*} [Field K] [Fintype I] [Nonempty I] [Field F]
  (ρ : MvPolynomial I K →+* F) (hρ : Function.Injective ρ)
include hρ

theorem chart_descent {e : ℕ} (c : I → I → F)
    (hf : ∀ i a, ∃ n : ℕ, ∃ p : MvPolynomial I K,
      p.IsHomogeneous n ∧ ρ p = ρ (X i)^n * c i a)
    (hr : ∀ i, ∑ a, c i a * (ρ (X a) / ρ (X i)) = 0)
    (hglue : ∀ i j a, ρ (X i)^e * c i a = ρ (X j)^e * c j a) :
    ∃ ω : EulerForm K I e, ∀ i a, ρ (ω.coeff a) = ρ (X i)^e * c i a := by
  classical
  obtain ⟨o⟩ := (inferInstance : Nonempty I)
  let b := fun a => ρ (X o)^e * c o a
  have hc (a i : I) : b a = ρ (X i)^e * c i a := hglue o i a
  have hb (a i : I) : ∃ n : ℕ, ∃ p : MvPolynomial I K,
      p.IsHomogeneous (n+e) ∧ ρ p = ρ (X i)^n * b a := by
    obtain ⟨n,p,hp,he⟩ := hf i a
    refine ⟨n,p * X i ^ e,hp.mul (isHomogeneous_X_pow _ _),?_⟩
    rw [map_mul, map_pow, he, hc]
    ring
  have hz : ∑ a, ρ (X a) * b a = 0 := by
    rw [← mul_zero (ρ (X o)^e * ρ (X o)), ← hr o, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    dsimp [b]
    have ho := coordinate_nonzero ρ hρ o
    field_simp
  obtain ⟨ω,hω⟩ := polynomial_tuple ρ hρ b hb hz
  exact ⟨ω,fun i a => (hω a).trans (hc a i)⟩

end Descent
end
end RationalCurves.Projective
