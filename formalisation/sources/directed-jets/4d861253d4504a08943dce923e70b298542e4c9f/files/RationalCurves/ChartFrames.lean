import RationalCurves.ChartDifferentials
import MiyaokaMori.AlgebraicGeometry.Proj.Twist.WeightedProjNegativeFrame
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.SerreTwistProjectiveSpace

/-! Actual frames of O(-δ), with comparison on a pair of standard opens. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
open MiyaokaMori.WeightedJets.ProjTwisting
universe u
namespace RationalCurves.Projective
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type u} [Field K] {N : ℕ}
abbrev negLine (K : Type u) [Field K] (N m : ℕ) := projectiveSpaceTwist K N (-(m : ℤ))

theorem power_avoids (K : Type u) [Field K] {N : ℕ} (m : ℕ) (i : Fin (N+1))
    (x : D K i) : (X i : Coord K N)^m ∉ x.val.asHomogeneousIdeal :=
  fun h => x.property (x.val.isPrime.mem_of_pow_mem m h)

def inverseFrame (K : Type u) [Field K] {N : ℕ} (m : ℕ) (i : Fin (N+1)) :
    Γ(negLine K N m,D K i) :=
  inverseSection (grading K N) m (X i ^ m) (isHomogeneous_X_pow i m) (power_avoids K m i)

theorem inverseFrame_basis (K : Type u) [Field K] {N : ℕ} (m : ℕ) (i : Fin (N+1)) :
    Scheme.Modules.IsFrame (negLine K N m) (D K i) (inverseFrame K m i) :=
  isFrame_inverseSection (grading K N) m _ _ _ (power_avoids K m i)

variable {A : (ProjectiveSpace N K).Opens} {m : ℕ}

def negValue (ha : originPrime K N ∈ A) (v : Γ(negLine K N m,A)) : Rat K N :=
  IsLocalization.lift (S := Localization (⊥ : Ideal (Coord K N)).primeCompl)
    (primeUnits (K := K) (N := N)) (v.val ⟨originPrime K N,ha⟩)

theorem negValue_smul (ha : originPrime K N ∈ A)
    (r : Γ(ProjectiveSpace N K,A)) (v : Γ(negLine K N m,A)) :
    negValue ha (r • v) = atPrime ha r * negValue ha v := by
  exact map_mul (IsLocalization.lift (primeUnits (K := K) (N := N)))
    (primeValue ha r) (v.val ⟨_,ha⟩)

theorem negValue_frame (ha : originPrime K N ∈ A) (m : ℕ)
    (i : Fin (N+1)) (h : A ≤ D K i) :
    negValue ha ((negLine K N m).res h (inverseFrame K m i)) * z K i^m = 1 := by
  have hi : X i ^ m ∈ (⊥ : Ideal (Coord K N)).primeCompl :=
    fun he => pow_ne_zero m (X_ne_zero i) (Ideal.mem_bot.mp he)
  let r : Localization (⊥ : Ideal (Coord K N)).primeCompl := Localization.mk 1 ⟨X i ^ m,hi⟩
  change IsLocalization.lift (primeUnits (K := K) (N := N)) r * fraction K N (X i) ^ m = 1
  rw [← map_pow, ← IsLocalization.lift_eq (S := Localization (⊥ : Ideal (Coord K N)).primeCompl)
    (primeUnits (K := K) (N := N)) (X i ^ m), ← map_mul]
  unfold r
  rw [Localization.mk_eq_mk', IsLocalization.mk'_spec, map_one, map_one]

theorem negFrame_scale (ha : originPrime K N ∈ A) (m : ℕ)
    (i j : Fin (N+1)) (hi : A ≤ D K i) (hj : A ≤ D K j) :
    ∃ r : Γ(ProjectiveSpace N K,A),
      r • (negLine K N m).res hj (inverseFrame K m j) =
        (negLine K N m).res hi (inverseFrame K m i) ∧
      z K i ^ m * atPrime ha r = z K j ^ m := by
  obtain ⟨r,hr⟩ := (inverseFrame_basis K m j A hj).surjective
    ((negLine K N m).res hi (inverseFrame K m i))
  refine ⟨r,hr,?_⟩
  have h := congrArg (negValue ha (m := m)) hr
  dsimp only at h
  rw [negValue_smul] at h
  have hs := negValue_frame ha m i hi
  rw [← h] at hs
  calc
    _ = (atPrime ha r * negValue ha ((negLine K N m).res hj (inverseFrame K m j)) *
        z K i ^ m) * z K j ^ m := by
      conv_lhs => rw [← mul_one (z K i ^ m * atPrime ha r),
        ← negValue_frame ha m j hj]
      ring
    _ = _ := by rw [hs, one_mul]

end
end RationalCurves.Projective
