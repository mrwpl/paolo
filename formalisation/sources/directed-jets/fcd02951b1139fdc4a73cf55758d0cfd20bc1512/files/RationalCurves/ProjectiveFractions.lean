import RationalCurves.ProjectiveEquations
import RationalCurves.HomogeneousDescent
import Mathlib.RingTheory.Localization.FractionRing

/-! Affine charts at the degree-zero prime. Values are compared in the
fraction field of the full homogeneous coordinate ring. This *test* field
does not replace the base field of the variety or of the conclusion. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
universe u
namespace RationalCurves.Projective
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

abbrev Coord (K : Type u) (N : ℕ) [Field K] := MvPolynomial (Fin (N+1)) K
abbrev Rat (K : Type u) (N : ℕ) [Field K] := FractionRing (Coord K N)

variable {K : Type u} [Field K] {N : ℕ}

abbrev D (K : Type u) [Field K] {N : ℕ} (i : Fin (N+1)) : (ProjectiveSpace N K).Opens :=
  (standard K i).val

def originPrime (K : Type u) [Field K] (N : ℕ) : ProjectiveSpace N K :=
  { asHomogeneousIdeal := ⊥
    isPrime := by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance
    not_irrelevant_le := by
      intro h
      have hx : X (0 : Fin (N+1)) ∈ (⊥ : HomogeneousIdeal (grading K N)) :=
        h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (isHomogeneous_X K 0))
      exact X_ne_zero (0 : Fin (N+1)) (Ideal.mem_bot.mp hx) }

theorem origin_mem (K : Type u) [Field K] {N : ℕ} (i : Fin (N+1)) :
    originPrime K N ∈ D K i :=
  fun hx => X_ne_zero i (Ideal.mem_bot.mp hx)

abbrev fraction (K : Type u) [Field K] (N : ℕ) :=
  algebraMap (Coord K N) (Rat K N)

abbrev z (K : Type u) [Field K] {N : ℕ} (a : Fin (N+1)) := fraction K N (X a)

theorem z_ne (K : Type u) [Field K] {N : ℕ} (a : Fin (N+1)) : z K a ≠ 0 :=
  coordinate_nonzero (fraction K N) (IsFractionRing.injective _ _) a

def primeValue {A : (ProjectiveSpace N K).Opens} (hA : originPrime K N ∈ A) :
    Γ(ProjectiveSpace N K,A) →+* Localization (⊥ : Ideal (Coord K N)).primeCompl where
  toFun s := (s.1 ⟨originPrime K N,hA⟩).val
  map_one' := HomogeneousLocalization.val_one
  map_zero' := HomogeneousLocalization.val_zero
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _
  map_add' _ _ := HomogeneousLocalization.val_add _ _

theorem primeUnits (p : (⊥ : Ideal (Coord K N)).primeCompl) :
    IsUnit ((fraction K N) p.val) :=
  isUnit_iff_ne_zero.mpr (fun h => p.property (Ideal.mem_bot.mpr
    (IsFractionRing.injective _ _ (h.trans (map_zero (fraction K N)).symm))))

def atPrime {A : (ProjectiveSpace N K).Opens} (hA : originPrime K N ∈ A) :
    Γ(ProjectiveSpace N K,A) →+* Rat K N :=
  (IsLocalization.lift (primeUnits (K := K) (N := N))).comp (primeValue hA)

theorem atPrime_res {A B : (ProjectiveSpace N K).Opens} (h : B ≤ A)
    (hB : originPrime K N ∈ B) (s : Γ(ProjectiveSpace N K,A)) :
    atPrime hB ((ProjectiveSpace N K).presheaf.map (homOfLE h).op s) =
      atPrime (h hB) s := rfl

def divided (i : Fin (N+1)) {n : ℕ} (p : Coord K N) (hp : p.IsHomogeneous n) :
    Γ(ProjectiveSpace N K, D K i) :=
  Proj.awayToSection (grading K N) (X i)
    (HomogeneousLocalization.Away.mk (grading K N) (isHomogeneous_X K i) n p
      (by rw [smul_eq_mul, mul_one]; exact hp))

theorem divided_value (i : Fin (N+1)) {n : ℕ} (p : Coord K N) (hp : p.IsHomogeneous n)
    (x : D K i) :
    ((divided i p hp).val x).val =
      Localization.mk p ⟨X i ^ n, (Submonoid.powers_le.mpr x.property)
        (Submonoid.pow_mem _ (Submonoid.mem_powers _) n)⟩ := by
  unfold divided
  erw [ProjectiveSpectrum.Proj.awayToSection_apply]
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk',
    Localization.mk_eq_mk']
  rfl

theorem atPrime_divided (i : Fin (N+1)) {n : ℕ} (p : Coord K N) (hp : p.IsHomogeneous n) :
    atPrime (origin_mem K i) (divided i p hp) = fraction K N p / z K i ^ n := by
  have h : X i ^ n ∈ (⊥ : Ideal (Coord K N)).primeCompl :=
    fun h => pow_ne_zero n (X_ne_zero i) (Ideal.mem_bot.mp h)
  have he : primeValue (origin_mem K i) (divided i p hp) =
      Localization.mk p ⟨X i ^ n,h⟩ := divided_value i p hp ⟨_,origin_mem K i⟩
  rw [atPrime, RingHom.comp_apply, he, Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec ..).mpr
  change fraction K N p = fraction K N (X i ^ n) * _
  rw [map_pow]
  exact (mul_div_cancel₀ _ (pow_ne_zero _ (z_ne K i))).symm

theorem chart_fraction (i : Fin (N+1)) (s : Γ(ProjectiveSpace N K,D K i)) :
    ∃ (n : ℕ) (p : Coord K N) (h : p.IsHomogeneous n), divided i p h = s := by
  let a := Proj.basicOpenIsoAway (grading K N) (X i) (isHomogeneous_X K i) Nat.one_pos
  obtain ⟨n, p, hp, he⟩ :=
    HomogeneousLocalization.Away.mk_surjective _ (isHomogeneous_X K i) (a.inv s)
  refine ⟨n,p,by rw [smul_eq_mul, mul_one] at hp; exact hp, ?_⟩
  exact (congrArg a.hom he).trans (a.inv_hom_id_apply s)

theorem atPrime_injective (K : Type u) [Field K] {N : ℕ} (i : Fin (N+1)) :
    Function.Injective (atPrime (origin_mem K i)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  obtain ⟨n,p,hp,rfl⟩ := chart_fraction i s
  rw [atPrime_divided] at hs
  have hz := (div_eq_zero_iff.mp hs).resolve_right (pow_ne_zero n (z_ne K i))
  have hp0 : p = 0 := IsFractionRing.injective _ _ (hz.trans (map_zero (fraction K N)).symm)
  subst p
  unfold divided
  rw [show HomogeneousLocalization.Away.mk (grading K N) (isHomogeneous_X K i) n 0 _ = 0 by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
      Localization.mk_eq_mk', IsLocalization.mk'_zero]]
  exact map_zero _

def ratio (K : Type u) [Field K] {N : ℕ} (i a : Fin (N+1)) :
    Γ(ProjectiveSpace N K,D K i) := divided i (X a) (isHomogeneous_X K a)

theorem ratio_eval (K : Type u) [Field K] {N : ℕ} (i a : Fin (N+1)) :
    atPrime (origin_mem K i) (ratio K i a) = z K a / z K i := by
  rw [ratio, atPrime_divided, pow_one]

theorem ratio_self (K : Type u) [Field K] {N : ℕ} (i : Fin (N+1)) :
    ratio K i i = 1 := by
  apply atPrime_injective K i
  rw [ratio_eval, map_one, div_self (z_ne K i)]

end
end RationalCurves.Projective
