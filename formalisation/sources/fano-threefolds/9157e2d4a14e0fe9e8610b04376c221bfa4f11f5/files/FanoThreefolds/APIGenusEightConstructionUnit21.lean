import FanoThreefolds.APIGenusEightConstructionUnit20

open MvPolynomial
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Jets
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [Fintype σ]

private theorem chain (x : σ → K) (p : MvPolynomial σ k) :
    KaehlerDifferential.D k K (aeval x p) = ∑ j, aeval x (pderiv j p) • KaehlerDifferential.D k K (x j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq,add_smul,Finset.sum_add_distrib]
  | mul_X p i hp => simp [hp,Derivation.leibniz,add_smul,Finset.sum_add_distrib,Finset.smul_sum,mul_smul,smul_comm (x i),Pi.single_apply,apply_ite]

noncomputable def gradient {R : Type*} [CommRing R] [Algebra k R] {m : ℕ} (f : Fin m → MvPolynomial σ k) (g : MvPolynomial σ k) (x : σ → R) (s : Fin m → R) : Matrix σ (Fin m) R :=
  fun j i => aeval x (pderiv j (f i)) - s i * aeval x (pderiv j g)

/-- The equations fᵢ = sᵢg are nonsingular away from g=0 at algebraically independent parameters. -/
theorem generic_minor [CharZero k] {m : ℕ} (f : Fin m → MvPolynomial σ k) (g : MvPolynomial σ k)
    (x : σ → K) (s : Fin m → K) (hs : AlgebraicIndependent k s) (hg : aeval x g ≠ 0) (hf : ∀ i, aeval x (f i) = s i * aeval x g) :
    ∃ e : Fin m ↪ σ, ((gradient f g x s).submatrix e id).det ≠ 0 := by
  classical
  let D := KaehlerDifferential.D k K
  let M := gradient f g x s
  have eqn (i) : (aeval x g) • D (s i) = ∑ j, M j i • D (x j) := by
    have h := congrArg D (hf i)
    rw [D.leibniz] at h
    dsimp only [M,gradient]; simp only [sub_smul,Finset.sum_sub_distrib,mul_smul,←Finset.smul_sum]
    rw [eq_sub_iff_add_eq,←chain,←chain]; exact (add_comm _ _).trans h.symm
  apply (minor_iff M).2; intro c hc
  funext i
  apply Fintype.linearIndependent_iff.mp (independent_D hs) c _ i
  apply (smul_right_injective (M := Ω[K⁄k]) hg)
  change (aeval x g) • (∑ i, c i • D (s i)) = (aeval x g) • 0
  rw [smul_zero,Finset.smul_sum]
  calc
    _ = ∑ i, c i • ∑ j, M j i • D (x j) := Finset.sum_congr rfl fun i _ => (smul_comm _ _ _).trans (congrArg (c i • ·) (eqn i))
    _ = ∑ j, (M.mulVec c j) • D (x j) := by simp only [Finset.smul_sum,smul_smul,Matrix.mulVec,dotProduct,Finset.sum_smul]; rw [Finset.sum_comm]; simp only [mul_comm]
    _ = 0 := by simp [hc]
end FanoThreefolds.PanelE.API20261208.GenusEight.Jets
