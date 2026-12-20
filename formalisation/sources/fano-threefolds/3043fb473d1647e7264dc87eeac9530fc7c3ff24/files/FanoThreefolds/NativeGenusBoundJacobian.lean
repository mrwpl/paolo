import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.Ring

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
noncomputable section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
    {B : Type v} [CommRing B] [Algebra k B] {L : Type w} [CommRing L] [Algebra k L]

abbrev threeForms (k A : Type u) [Field k] [CommRing A] [Algebra k A] :=
  ↥(⋀[A]^3 Ω[A⁄k])

def differentials (k : Type u) [Field k] [Algebra k A] (x : Fin 3 → A) : threeForms k A :=
  exteriorPower.ιMulti A 3 (fun i => KaehlerDifferential.D k A (x i))

def jacobian (D : Fin 3 → Derivation k B B) (x : Fin 3 → B) : B :=
  (Matrix.of fun i j => D j (x i)).det

theorem jacobian_expansion (D : Fin 3 → Derivation k B B) (x : Fin 3 → B) :
    jacobian D x =
      D 0 (x 0) * D 1 (x 1) * D 2 (x 2) - D 0 (x 0) * D 2 (x 1) * D 1 (x 2)
      - D 1 (x 0) * D 0 (x 1) * D 2 (x 2) + D 1 (x 0) * D 2 (x 1) * D 0 (x 2)
      + D 2 (x 0) * D 0 (x 1) * D 1 (x 2) - D 2 (x 0) * D 1 (x 1) * D 0 (x 2) :=
  Matrix.det_fin_three (Matrix.of fun i j => D j (x i))

/-- Comparing the same three derivatives in two chart parameters
introduces one Jacobian factor, coming from the first derivative. -/
theorem jacobian_map (σ : B →ₐ[k] L)
    (D : Fin 3 → Derivation k B B) (E : Fin 3 → Derivation k L L) (c : L)
    (v : ∀ a, E 0 (σ a) = c * σ (D 0 a))
    (d : ∀ a, E 1 (σ a) = σ (D 1 a))
    (e : ∀ a, E 2 (σ a) = σ (D 2 a)) (x : Fin 3 → B) :
    jacobian E (σ ∘ x) = c * σ (jacobian D x) := by
  simp only [jacobian_expansion,Function.comp_apply,v,d,e,map_add,map_sub,map_mul]
  ring

section Evaluation
variable [Algebra A B] [IsScalarTower k A B]

private def restrictRows (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    (f : AlternatingMap B (Fin 3 → B) B (Fin 3)) :
    AlternatingMap A (Fin 3 → B) B (Fin 3) where
  toMultilinearMap := f.toMultilinearMap.restrictScalars A
  map_eq_zero_of_eq' := f.map_eq_zero_of_eq'

private def determinantOver (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    AlternatingMap A (Fin 3 → B) B (Fin 3) :=
  restrictRows A B (Matrix.detRowAlternating (n := Fin 3) (R := B))

/-- A single linear functional on top differential forms represents all
the Jacobians of triples of regular functions in the chart. -/
theorem volume_evaluation (D : Fin 3 → Derivation k B B) :
    ∃ f : threeForms k A →ₗ[A] B, ∀ x : Fin 3 → A,
      f (differentials k x) = jacobian D (algebraMap A B ∘ x) := by
  let t : Ω[A⁄k] →ₗ[A] (Fin 3 → B) := LinearMap.pi fun j =>
    ((D j).compAlgebraMap A).liftKaehlerDifferential
  let alt := (determinantOver A B).compLinearMap t
  refine ⟨exteriorPower.alternatingMapLinearEquiv alt,fun x => ?_⟩
  let u (i : Fin 3) := KaehlerDifferential.D k A (x i)
  refine (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti alt u).trans ?_
  refine (AlternatingMap.compLinearMap_apply (determinantOver A B) t u).trans ?_
  change Matrix.detRowAlternating (t ∘ u) =
    Matrix.detRowAlternating (fun i j => D j (algebraMap A B (x i)))
  apply congrArg Matrix.detRowAlternating
  funext i j
  exact Derivation.liftKaehlerDifferential_comp_D ((D j).compAlgebraMap A) (x i)

end Evaluation

/-- A trivialization of the canonical forms lets us take coefficients
of this functional without choosing any system of local parameters. -/
theorem jacobian_multiple (τ : A →ₐ[k] B) (D : Fin 3 → Derivation k B B)
    (F : Module.Dual A (threeForms k A)) (iso : Function.Bijective F) :
    ∃ p : B, ∀ x : Fin 3 → A, jacobian D (τ ∘ x) = τ (F (differentials k x)) * p := by
  letI : Algebra A B := τ.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r => (τ.commutes r).symm
  obtain ⟨f,hf⟩ := volume_evaluation (A := A) D
  obtain ⟨w,hw⟩ := iso.2 1
  refine ⟨f w,fun x => ?_⟩
  have eq : differentials k x = F (differentials k x) • w := by
    apply iso.1
    rw [map_smul,smul_eq_mul,hw,mul_one]
  refine (hf x).symm.trans ?_
  exact (congrArg f eq).trans ((f.map_smul _ w).trans (Algebra.smul_def _ _))

private theorem span_differentials (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Submodule.span A (Set.range (differentials k (A := A))) = ⊤ := by
  classical
  have gen : Set.range (differentials k (A := A)) =
      exteriorPower.ιMulti A 3 '' {a | Set.range a ⊆ Set.range (KaehlerDifferential.D k A)} := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,fun _ ⟨i,h⟩ => ⟨a i,h⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      choose b hb using fun j : Fin 3 => ha (Set.mem_range_self j)
      exact ⟨b,congrArg (exteriorPower.ιMulti A 3) (funext hb)⟩
  rw [gen]
  exact exteriorPower.ιMulti_span_of_span A 3 Ω[A⁄k] (KaehlerDifferential.span_range_derivation k A)

/-- Scalar coefficients agreeing on every wedge of exact differentials
agree on a volume form. No particular coordinate minor must be a unit. -/
theorem cancel_coefficients (τ : A →ₐ[k] B) (F : Module.Dual A (threeForms k A))
    (onto : Function.Surjective F) (p q : B)
    (h : ∀ x : Fin 3 → A, τ (F (differentials k x)) * p = τ (F (differentials k x)) * q) :
    p = q := by
  obtain ⟨w,hw⟩ := onto 1
  have mem : w ∈ Submodule.span A (Set.range (differentials k (A := A))) := by
    rw [span_differentials]
    trivial
  have eq : τ (F w) * p = τ (F w) * q := by
    refine Submodule.span_induction (p := fun z _ => τ (F z) * p = τ (F z) * q)
      ?_ ?_ ?_ ?_ mem
    · rintro _ ⟨x,rfl⟩
      exact h x
    · simp
    · intro u v _ _ hu hv
      rw [map_add,map_add,add_mul,add_mul,hu,hv]
    · intro r z _ hz
      rw [map_smul,smul_eq_mul,map_mul,mul_assoc,hz,mul_assoc]
  simpa only [hw,map_one,one_mul] using eq

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
