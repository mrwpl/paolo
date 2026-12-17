import FanoThreefolds.NativeGenusBoundLineFields

open Polynomial

universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericLine

private theorem transition_identity {L : Type*} [Field L] {T : L} (nz : T ≠ 0)
    {z q h r : L} (eq : T * h = z) (det : -(T⁻¹ ^ 2) * (z * q) = h * r) :
    z * q = z * (-T * r) := by
  calc
    z * q = -(T^2) * (-(T⁻¹ ^ 2) * (z * q)) := by field_simp
    _ = z * (-T * r) := by rw [det,← eq]; ring

variable {k : Type u} [Field k] [CharZero k] {K : Type v} [Field K] [Algebra k K]
    {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra k A] [Algebra k B] [Algebra k R]

set_option maxHeartbeats 600000 in
/-- Two affine charts of a line in a threefold cannot contain the generic
point if the canonical bundle has degree −1 there. The hypotheses record
the actual chart maps and the coordinates of the anticanonical sections
on the two charts and their overlap. -/
theorem no_generic_line_of_charts [IsDomain A] [Algebra.FiniteType k A]
    (dim : ringKrullDim A = 3)
    (φ : A →ₐ[k] K[X]) (ψ : B →ₐ[k] K[X])
    (t : A) (ht : φ t = X)
    (a : K) (generic : Function.Injective (fun x => aeval a (φ x)))
    (i : A →ₐ[k] R) (j : B →ₐ[k] R) (χ : R →ₐ[k] lineField K)
    (left : ∀ x, χ (i x) = aeval (parameter K) (φ x))
    (right : ∀ y, χ (j y) = aeval (parameter K)⁻¹ (ψ y))
    (F : Module.Dual A (threeForms k A)) (G : Module.Dual B (threeForms k B))
    (H : Module.Dual R (threeForms k R))
    (isoF : Function.Bijective F) (isoG : Function.Bijective G) (isoH : Function.Bijective H)
    (first : ∀ x : Fin 3 → A,
      χ (H (differentials k (i ∘ x))) = aeval (parameter K) (φ (F (differentials k x))))
    (second : ∀ y : Fin 3 → B,
      parameter K * χ (H (differentials k (j ∘ y))) =
        aeval (parameter K)⁻¹ (ψ (G (differentials k y)))) :
    False := by
  let T := parameter K
  have tr : Transcendental K T := transcendental_fraction K
  obtain ⟨D,E,w,nz⟩ := nonzero_jacobian dim φ t ht a generic
  let d := derivatives D E
  obtain ⟨δ,left_jac,right_jac⟩ := common_derivatives D E
  obtain ⟨p,hp⟩ := jacobian_multiple φ d F isoF
  obtain ⟨q,hq⟩ := jacobian_multiple ψ d G isoG
  obtain ⟨r,hr⟩ := jacobian_multiple χ δ H isoH
  have leftEq : aeval T p = r := by
    let τ : A →ₐ[k] lineField K :=
      ((aeval T : K[X] →ₐ[K] lineField K).restrictScalars k).comp φ
    apply cancel_coefficients τ F isoF.2
    intro x
    change aeval T (φ (F (differentials k x))) * aeval T p =
      aeval T (φ (F (differentials k x))) * r
    have comp : aeval T ∘ (φ ∘ x) = χ ∘ (i ∘ x) := funext fun b => (left (x b)).symm
    calc
      _ = aeval T (jacobian d (φ ∘ x)) := by rw [hp x,map_mul]
      _ = jacobian δ (aeval T ∘ (φ ∘ x)) := (left_jac (φ ∘ x)).symm
      _ = χ (H (differentials k (i ∘ x))) * r := by rw [comp,hr]
      _ = _ := congrArg (· * r) (first x)
  have rightEq : aeval T⁻¹ q = -T * r := by
    let τ : B →ₐ[k] lineField K :=
      ((aeval T⁻¹ : K[X] →ₐ[K] lineField K).restrictScalars k).comp ψ
    apply cancel_coefficients τ G isoG.2
    intro y
    change aeval T⁻¹ (ψ (G (differentials k y))) * aeval T⁻¹ q =
      aeval T⁻¹ (ψ (G (differentials k y))) * (-T * r)
    have comp : aeval T⁻¹ ∘ (ψ ∘ y) = χ ∘ (j ∘ y) := funext fun b => (right (y b)).symm
    apply transition_identity tr.ne_zero (second y)
    calc
      _ = -(T⁻¹ ^ 2) * aeval T⁻¹ (jacobian d (ψ ∘ y)) := by rw [hq y,map_mul]
      _ = jacobian δ (aeval T⁻¹ ∘ (ψ ∘ y)) := (right_jac (ψ ∘ y)).symm
      _ = χ (H (differentials k (j ∘ y))) * r := by rw [comp,hr]
  have zero := polynomial_obstruction T tr p q (rightEq.trans (congrArg (-T * ·) leftEq.symm))
  apply nz
  exact (hp w).trans (by rw [zero,mul_zero])

end FanoThreefolds.PanelE.GenusBound.GenericLine
