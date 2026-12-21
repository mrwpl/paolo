import FanoThreefolds.NativeGenusBoundRationalValue
import FanoThreefolds.NativeGenusBoundLineFields
import Mathlib.Tactic.FinCases

/-! Evaluation of the three-dimensional canonical determinant along
a rational parametrization. The coefficient at a mark vanishes if
the two horizontal motions there are dependent. -/

open Polynomial

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.GenericConic
open GenericLine
noncomputable section

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]
  {L : Type w} [Field L] [Algebra K L] [Algebra k L]
  {A : Type u} [CommRing A] [Algebra k A]

/-- A choice of the parameter direction and two coefficient
operators, expressed on the polynomial subring of the rational field. -/
def ChartDerivatives (T : L) (D E : Derivation k K K)
    (δ : Fin 3 → Derivation k L L) : Prop :=
  (∀ p : K[X], δ 0 (aeval T p) = aeval T (vertical k p)) ∧
  (∀ p : K[X], δ 1 (aeval T p) = aeval T (horizontal D p)) ∧
  (∀ p : K[X], δ 2 (aeval T p) = aeval T (horizontal E p))

def reciprocalDirections (T : L) (δ : Fin 3 → Derivation k L L) :
    Fin 3 → Derivation k L L := ![-(T^2) • δ 0,δ 1,δ 2]

theorem reciprocal_jacobian (T : L) (δ : Fin 3 → Derivation k L L) (x : Fin 3 → L) :
    jacobian (reciprocalDirections T δ) x = -(T^2) * jacobian δ x := by
  exact jacobian_map (AlgHom.id k L) δ (reciprocalDirections T δ) (-(T^2))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x

private theorem affine_derivation (d : Derivation k K[X] K[X]) :
    ∃ δ : Derivation k (lineField K) (lineField K), ∀ p : K[X],
      δ (aeval (parameter K) p) = aeval (parameter K) (d p) := by
  obtain ⟨δ,h⟩ := extend_to_fraction d
  refine ⟨δ,fun p => ?_⟩
  unfold parameter
  rw [aeval_fraction,aeval_fraction,h]

theorem chart_derivatives (D E : Derivation k K K) :
    ∃ δ : Fin 3 → Derivation k (lineField K) (lineField K),
      ChartDerivatives (parameter K) D E δ ∧
      ChartDerivatives (parameter K)⁻¹ D E (reciprocalDirections (parameter K) δ) := by
  let T := parameter K
  obtain ⟨V,v⟩ := affine_derivation (vertical k (K:=K))
  obtain ⟨d,d₀⟩ := affine_derivation (horizontal D)
  obtain ⟨e,e₀⟩ := affine_derivation (horizontal E)
  have vi := vertical_change (K:=K) T V
    (fun a => by simpa only [aeval_C,vertical_C,map_zero] using v (C a))
    (by simpa only [aeval_X,vertical_X,map_one] using v X)
  have di := horizontal_change T D d
    (fun a => by simpa only [aeval_C,horizontal_C] using d₀ (C a))
    (by simpa only [aeval_X,horizontal_X,map_zero] using d₀ X)
  have ei := horizontal_change T E e
    (fun a => by simpa only [aeval_C,horizontal_C] using e₀ (C a))
    (by simpa only [aeval_X,horizontal_X,map_zero] using e₀ X)
  refine ⟨![V,d,e],⟨v,d₀,e₀⟩,?_,di,ei⟩
  intro p
  change -(T^2) * V (aeval T⁻¹ p) = aeval T⁻¹ (vertical k p)
  rw [vi]
  have nz : T ≠ 0 := (transcendental_fraction K).ne_zero
  field_simp

def alternating {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

theorem jacobian_alternating (δ : Fin 3 → Derivation k L L) (x : Fin 3 → L) :
    jacobian δ x = alternating (δ 0 ∘ x) (δ 1 ∘ x) (δ 2 ∘ x) := by
  simp only [jacobian_expansion,alternating,Function.comp_apply]
  ring

theorem Value.alternating_value {T : L} {a : K} {u v w : Fin 3 → L} {p q r : Fin 3 → K}
    (hu : ∀ i, Value T a (u i) (p i)) (hv : ∀ i, Value T a (v i) (q i))
    (hw : ∀ i, Value T a (w i) (r i)) :
    Value T a (alternating u v w) (alternating p q r) :=
  (((hu 0).mul (((hv 1).mul (hw 2)).sub ((hv 2).mul (hw 1)))).sub
    ((hu 1).mul (((hv 0).mul (hw 2)).sub ((hv 2).mul (hw 0))))).add
      ((hu 2).mul (((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))))

variable {T : L} {D E : Derivation k K K} {δ : Fin 3 → Derivation k L L}
  {τ : A →ₐ[k] L} {F : Module.Dual A (threeForms k A)} {p : L}

def Coefficient (δ : Fin 3 → Derivation k L L) (τ : A →ₐ[k] L)
    (F : Module.Dual A (threeForms k A)) (p : L) : Prop :=
  ∀ x : Fin 3 → A, jacobian δ (τ ∘ x) = τ (F (differentials k x)) * p

theorem Coefficient.reciprocal (h : Coefficient δ τ F p) (T : L) :
    Coefficient (reciprocalDirections T δ) τ F (-(T^2) * p) := by
  intro x
  rw [reciprocal_jacobian,h x]
  ring

private theorem denominator (ψ : A →ₐ[k] K) (onto : Function.Surjective F) :
    ∃ x : Fin 3 → A, ψ (F (differentials k x)) ≠ 0 := by
  by_contra! dead
  exact zero_ne_one (cancel_coefficients ψ F onto 0 1 (fun x => by rw [dead,zero_mul,zero_mul]))

theorem Coefficient.regular (h : Coefficient δ τ F p) (onto : Function.Surjective F)
    (tr : Transcendental K T) (ops : ChartDerivatives T D E δ)
    (a : K) (ψ : A →ₐ[k] K) (spec : ∀ x, Value T a (τ x) (ψ x)) :
    ∃ c, Value T a p c := by
  obtain ⟨x,nz⟩ := denominator ψ onto
  choose u hu using fun i => (spec (x i)).differentiate tr (δ 0) (vertical k) ops.1
  choose v hv using fun i => (spec (x i)).differentiate tr (δ 1) (horizontal D) ops.2.1
  choose w hw using fun i => (spec (x i)).differentiate tr (δ 2) (horizontal E) ops.2.2
  have j : Value T a (jacobian δ (τ ∘ x)) (alternating u v w) := by
    rw [jacobian_alternating]
    exact Value.alternating_value (fun i => (hu i).1) (fun i => (hv i).1) (fun i => (hw i).1)
  have b := spec (F (differentials k x))
  have kx := j.div b tr nz
  rw [h x,mul_comm,mul_div_cancel_right₀ _ (b.ne_zero tr nz)] at kx
  exact ⟨_,kx⟩

/-- The two horizontal operators here differentiate only the residue
coordinates, even when the chosen chart uses a nonconstant denominator. -/
theorem jacobian_at_origin (tr : Transcendental K T) (ops : ChartDerivatives T D E δ)
    (ψ : A →ₐ[k] K) (spec : ∀ x, Value T 0 (τ x) (ψ x)) (x : Fin 3 → A)
    (u : Fin 3 → K) (hu : ∀ i, Value T 0 (δ 0 (τ (x i))) (u i)) :
    Value T 0 (jacobian δ (τ ∘ x)) (alternating u (D ∘ ψ ∘ x) (E ∘ ψ ∘ x)) := by
  rw [jacobian_alternating]
  exact Value.alternating_value hu
    (fun i => (spec (x i)).horizontal_value tr _ D (map_zero D) ops.2.1)
    (fun i => (spec (x i)).horizontal_value tr _ E (map_zero E) ops.2.2)

def Dependent (ψ : A →ₐ[k] K) : Prop :=
  ∀ D E : Derivation k K K, ∀ x y : A, D (ψ x) * E (ψ y) = D (ψ y) * E (ψ x)

theorem Coefficient.vanishes_at_origin (h : Coefficient δ τ F p)
    (onto : Function.Surjective F) (tr : Transcendental K T) (ops : ChartDerivatives T D E δ)
    (ψ : A →ₐ[k] K) (spec : ∀ x, Value T 0 (τ x) (ψ x)) (dep : Dependent ψ) :
    Value T (0 : K) p 0 := by
  obtain ⟨x,nz⟩ := denominator ψ onto
  choose u hu using fun i => (spec (x i)).differentiate tr (δ 0) (vertical k) ops.1
  have j := jacobian_at_origin tr ops ψ spec x u (fun i => (hu i).1)
  have zero : alternating u (D ∘ ψ ∘ x) (E ∘ ψ ∘ x) = 0 := by
    simp only [alternating,Function.comp_apply]
    rw [dep D E (x 1) (x 2),dep D E (x 0) (x 2),dep D E (x 0) (x 1)]
    ring
  have b := spec (F (differentials k x))
  have kx := j.div b tr nz
  rw [h x,mul_comm,mul_div_cancel_right₀ _ (b.ne_zero tr nz),zero,zero_div] at kx
  exact kx

theorem Coefficient.nonzero_at_mark (h : Coefficient δ τ F p)
    (tr : Transcendental K T) (ops : ChartDerivatives T D E δ)
    (ψ : A →ₐ[k] K) (spec : ∀ x, Value T 0 (τ x) (ψ x))
    (t x y : A) (c : K) (nz : c ≠ 0) (v : Value T 0 (δ 0 (τ t)) c)
    (dt : D (ψ t) = 0) (et : E (ψ t) = 0)
    (dx : D (ψ x) = 1) (ex : E (ψ x) = 0)
    (dy : D (ψ y) = 0) (ey : E (ψ y) = 1) : p ≠ 0 := by
  obtain ⟨b,hb,_⟩ := (spec x).differentiate tr (δ 0) (vertical k) ops.1
  obtain ⟨d,hd,_⟩ := (spec y).differentiate tr (δ 0) (vertical k) ops.1
  let w : Fin 3 → A := ![t,x,y]
  let u : Fin 3 → K := ![c,b,d]
  have vu : ∀ i, Value T 0 (δ 0 (τ (w i))) (u i) := by
    intro i
    fin_cases i
    · exact v
    · exact hb
    · exact hd
  have j := jacobian_at_origin tr ops ψ spec w u vu
  have eq : alternating u (D ∘ ψ ∘ w) (E ∘ ψ ∘ w) = c := by
    simp [alternating,u,w,dt,et,dx,ex,dy,ey]
  have live := j.ne_zero tr (by rw [eq]; exact nz)
  intro dead
  exact live ((h w).trans (by rw [dead,mul_zero]))

end
end FanoThreefolds.PanelE.GenusBound.GenericConic
