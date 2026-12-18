import FanoThreefolds.NativeGenusBoundGenericDirections
import FanoThreefolds.NativeGenusBoundReciprocal
import FanoThreefolds.NativeGenusBoundJacobian

open Polynomial

universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
noncomputable section

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]
  {A : Type u} [CommRing A] [Algebra k A]

def derivatives (D E : Derivation k K K) : Fin 3 → Derivation k K[X] K[X] :=
  ![vertical k,horizontal D,horizontal E]

/-- Evaluation at the generic point gives a triangular Jacobian matrix
whose diagonal entries are all one. -/
theorem nonzero_jacobian [CharZero k] [IsDomain A] [Algebra.FiniteType k A]
    (dim : ringKrullDim A = 3) (φ : A →ₐ[k] K[X]) (t : A) (ht : φ t = X)
    (a : K) (generic : Function.Injective (fun r => aeval a (φ r))) :
    ∃ D E : Derivation k K K, ∃ w : Fin 3 → A,
      jacobian (derivatives D E) (φ ∘ w) ≠ 0 := by
  let η : A →ₐ[k] K := ((aeval a : K[X] →ₐ[K] K).restrictScalars k).comp φ
  obtain ⟨x,y,D,E,dt,et,dx,ex,dy,ey⟩ := horizontal_directions dim φ t ht η generic
  have coord : η t = a := by
    change aeval a (φ t) = a
    rw [ht,aeval_X]
  rw [coord] at dt et
  have dx' := (horizontal_at D a dt (φ x)).trans dx
  have dy' := (horizontal_at D a dt (φ y)).trans dy
  have ex' := (horizontal_at E a et (φ x)).trans ex
  have ey' := (horizontal_at E a et (φ y)).trans ey
  refine ⟨D,E,![t,x,y],?_⟩
  have eq : jacobian (derivatives D E) (φ ∘ ![t,x,y]) =
      horizontal D (φ x) * horizontal E (φ y) - horizontal E (φ x) * horizontal D (φ y) := by
    simp [jacobian_expansion,derivatives,ht]
  intro zero
  have evalZero := congrArg (aeval a : K[X] →ₐ[K] K) (eq.symm.trans zero)
  rw [map_sub,map_mul,map_mul,dx',dy',ex',ey',map_zero] at evalZero
  simpa using evalZero

abbrev lineField (K : Type v) [Field K] := FractionRing K[X]

def parameter (K : Type v) [Field K] : lineField K := algebraMap K[X] (lineField K) X

private theorem extend_at_parameter (D : Derivation k K[X] K[X]) :
    ∃ δ : Derivation k (lineField K) (lineField K), ∀ p : K[X],
      δ (aeval (parameter K) p) = aeval (parameter K) (D p) := by
  obtain ⟨δ,ext⟩ := extend_to_fraction D
  refine ⟨δ,fun p => ?_⟩
  unfold parameter
  rw [aeval_fraction,aeval_fraction]
  exact ext p

private theorem at_constants (D : Derivation k K K) :
    ∃ δ : Derivation k (lineField K) (lineField K),
      (∀ p : K[X], δ (aeval (parameter K) p) = aeval (parameter K) (horizontal D p)) ∧
      ∀ p : K[X], δ (aeval (parameter K)⁻¹ p) = aeval (parameter K)⁻¹ (horizontal D p) := by
  obtain ⟨δ,ext⟩ := extend_at_parameter (horizontal D)
  refine ⟨δ,ext,horizontal_change (parameter K) D δ ?_ ?_⟩
  · intro a
    simpa only [aeval_C,horizontal_C] using ext (C a)
  · simpa only [aeval_X,horizontal_X,map_zero] using ext X

private theorem at_variable (k K : Type*) [Field k] [Field K] [Algebra k K] :
    ∃ δ : Derivation k (lineField K) (lineField K),
      (∀ p : K[X], δ (aeval (parameter K) p) = aeval (parameter K) (vertical k p)) ∧
      ∀ p : K[X], δ (aeval (parameter K)⁻¹ p) =
        -((parameter K)⁻¹ ^ 2) * aeval (parameter K)⁻¹ (vertical k p) := by
  obtain ⟨δ,ext⟩ := extend_at_parameter (vertical k (K := K))
  refine ⟨δ,ext,vertical_change (parameter K) δ ?_ ?_⟩
  · intro a
    simpa only [aeval_C,vertical_C,map_zero] using ext (C a)
  · simpa only [aeval_X,vertical_X,map_one] using ext X

/-- A single triple of derivations in the common rational function
field evaluates the first chart unchanged and the second with the
factor −1/T². -/
theorem common_derivatives (D E : Derivation k K K) :
    ∃ δ : Fin 3 → Derivation k (lineField K) (lineField K),
      (∀ x : Fin 3 → K[X], jacobian δ (aeval (parameter K) ∘ x) =
        aeval (parameter K) (jacobian (derivatives D E) x)) ∧
      (∀ x : Fin 3 → K[X], jacobian δ (aeval (parameter K)⁻¹ ∘ x) =
        -((parameter K)⁻¹ ^ 2) * aeval (parameter K)⁻¹ (jacobian (derivatives D E) x)) := by
  obtain ⟨V,v₀,v₁⟩ := at_variable k K
  obtain ⟨d,d₀,d₁⟩ := at_constants D
  obtain ⟨e,e₀,e₁⟩ := at_constants E
  let δ : Fin 3 → Derivation k (lineField K) (lineField K) := ![V,d,e]
  let ev (z : lineField K) := (aeval z : K[X] →ₐ[K] lineField K).restrictScalars k
  refine ⟨δ,?_,?_⟩
  · intro x
    exact (jacobian_map (ev (parameter K)) (derivatives D E) δ 1
      (fun p => (v₀ p).trans (one_mul _).symm) d₀ e₀ x).trans (one_mul _)
  · intro x
    exact jacobian_map (ev (parameter K)⁻¹) (derivatives D E) δ
      (-((parameter K)⁻¹ ^ 2)) v₁ d₁ e₁ x

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
