import RationalCurves.ProjectiveConstants
import RationalCurves.EulerCharts
import RationalCurves.SheafFrames
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.OmegaQuasicoherent

/-! The local Euler presentation of actual differentials on projective space.
Use the relative Kähler comparison on affine opens, then test on the
ambient independent variables at the generic point. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
universe u
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {K : Type u} [Field K] {N : ℕ}

abbrev cot (K : Type u) [Field K] (N : ℕ) := Omega (proj K N)

def diff {A : (ProjectiveSpace N K).Opens} (f : Γ(ProjectiveSpace N K,A)) :
    Γ(cot K N,A) :=
  (Omega.universalDerivation (proj K N)).d (X := op A) f

theorem diff_res {A B : (ProjectiveSpace N K).Opens} (h : B ≤ A)
    (f : Γ(ProjectiveSpace N K,A)) :
    sectionRes (cot K N) h (diff f) = diff (restriction (X := ProjectiveSpace N K) h f) :=
  ((Omega.universalDerivation (proj K N)).d_map (X := op A) (homOfLE h).op f).symm

theorem chart_expansion (i : Fin (N+1)) (w : Γ(cot K N,D K i)) :
    ∃ c : Fin (N+1) → Γ(ProjectiveSpace N K,D K i),
      (∑ a, c a * ratio K i a) = 0 ∧ ∑ a, c a • diff (ratio K i a) = w := by
  let R := Γ(ProjectiveSpace N K,D K i)
  let B := Γ(base K,⊤)
  let _ : Algebra B R := (scalars (D K i)).toAlgebra
  have hu : IsAffineOpen (D K i) := (standard K i).property
  let e := Omega_appIso (proj K N) (isAffineOpen_top _) hu le_top
  obtain ⟨b,hb⟩ := chart_spanning (B := B) (ratio K i) (chartMap K i)
    (chartMap_surj K i) (fun v => ⟨_,chartMap_constant i v⟩)
    (fun j => ⟨j.val,chartMap_variable K i j⟩) (e w)
  obtain ⟨c,hc,he⟩ := chart_normalize (B := B) (ratio K i) i (ratio_self K i) b
  refine ⟨c,hc,e.injective ?_⟩
  rw [map_sum, ← hb, ← he]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  exact congrArg (c a • ·)
    (Omega_appIso_d (proj K N) (isAffineOpen_top _) hu le_top (ratio K i a))

variable {A : (ProjectiveSpace N K).Opens}

theorem kills_constants (ha : originPrime K N ∈ A) (d : Derivation K (Rat K N) (Rat K N))
    (t : Γ(base K,⊤)) : d (atPrime ha (scalars A t)) = 0 := by
  let c := (Scheme.ΓSpecIso (CommRingCat.of K)).hom t
  have e : (Scheme.ΓSpecIso (CommRingCat.of K)).inv c = t := Iso.hom_inv_id_apply _ t
  rw [← e, eval_constant]
  have ef : fraction K N (C c) = algebraMap K (Rat K N) c :=
    (IsScalarTower.algebraMap_apply K (Coord K N) (Rat K N) c).symm
  rw [ef, d.map_algebraMap]

def testForm (hA : IsAffineOpen A) (ha : originPrime K N ∈ A)
    (d : Derivation K (Rat K N) (Rat K N)) : Γ(cot K N,A) →ₛₗ[atPrime ha] Rat K N :=
  letI : Algebra Γ(base K,⊤) Γ(ProjectiveSpace N K,A) := (scalars A).toAlgebra
  (evaluateLinear (B := Γ(base K,⊤)) (atPrime ha) d (kills_constants ha d)).comp
    (Omega_appIso (proj K N) (isAffineOpen_top _) hA le_top).toLinearMap

theorem testForm_d (hA : IsAffineOpen A) (ha : originPrime K N ∈ A)
    (d : Derivation K (Rat K N) (Rat K N)) (x : Γ(ProjectiveSpace N K,A)) :
    testForm hA ha d (diff x) = d (atPrime ha x) := by
  letI : Algebra Γ(base K,⊤) Γ(ProjectiveSpace N K,A) := (scalars A).toAlgebra
  unfold testForm diff
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    Omega_appIso_d, evaluateLinear_d]

theorem testForm_coordinate (hA : IsAffineOpen A) (ha : originPrime K N ∈ A)
    (i a : Fin (N+1)) (h : A ≤ D K i) (w : Γ(cot K N,D K i))
    (c : Fin (N+1) → Γ(ProjectiveSpace N K,D K i))
    (hc : ∑ l, c l * ratio K i l = 0)
    (hw : ∑ l, c l • diff (ratio K i l) = w) :
    z K i * testForm hA ha (partialAt K (Rat K N) a) (sectionRes (cot K N) h w) =
      atPrime (origin_mem K i) (c a) := by
  let v := atPrime (origin_mem K i)
  have hrel : ∑ l, v (c l) * (z K l / z K i) = 0 := by
    have := congrArg v hc
    simpa only [v, map_sum, map_mul, map_zero, ratio_eval] using this
  rw [← hw, map_sum, map_sum]
  refine Eq.trans ?_ (normalized_partial (partialAt K (Rat K N) a) (z K)
    (fun l => v (c l)) i a (z_ne K i) (partial_X a) hrel)
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smulₛₗ, diff_res, map_smulₛₗ, testForm_d, smul_eq_mul]
  change v (c l) * partialAt K (Rat K N) a (v (ratio K i l)) = _
  rw [show v (ratio K i l) = _ from ratio_eval K i l]

theorem unique_expansion (i : Fin (N+1)) (w : Γ(cot K N,D K i)) :
    ∃! c : Fin (N+1) → Γ(ProjectiveSpace N K,D K i),
      (∑ a, c a * ratio K i a) = 0 ∧ ∑ a, c a • diff (ratio K i a) = w := by
  obtain ⟨b,hb,he⟩ := chart_expansion i w
  refine ⟨b,⟨hb,he⟩,?_⟩
  rintro c ⟨hc,hf⟩
  funext a
  apply atPrime_injective K i
  have hA : IsAffineOpen (D K i) := (standard K i).property
  exact (testForm_coordinate hA (origin_mem K i) i a le_rfl w c hc hf).symm.trans
    (testForm_coordinate hA (origin_mem K i) i a le_rfl w b hb he)

end
end RationalCurves.Projective
