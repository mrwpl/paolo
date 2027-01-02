import RationalCurves.JetAlgebra.ActualNonradialDensity
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Choose the manuscript's b from positive tangent degree, along jet
orders k=delta*b. Mathlib's elementary logarithmic bound for harmonic
numbers supplies divergence; no bend-and-break endpoint is used. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000

theorem harmonic_monotone : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem exists_harmonic_parameter (δ r : ℕ) (hδ : 0 < δ) (a d : ℝ) (hd : 0 < d) :
    ∃ b : ℕ, 0 < b ∧ a*r*δ < d*(harmonic (δ*b) : ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (a*r*δ/d))
  let b := n+1
  have hb : 0 < b := by omega
  have hbk : b ≤ δ*b := by simpa using Nat.mul_le_mul_right b hδ
  have hexp : Real.exp (a*r*δ/d) < ((b+1 : ℕ) : ℝ) :=
    hn.trans_le (by exact_mod_cast (by omega : n ≤ b+1))
  have hl : a*r*δ/d < (harmonic b : ℝ) :=
    ((Real.lt_log_iff_exp_lt (by positivity)).mpr hexp).trans_le (log_add_one_le_harmonic b)
  have hh : (harmonic b : ℝ) ≤ (harmonic (δ*b) : ℝ) := by
    exact_mod_cast harmonic_monotone hbk
  refine ⟨b,hb,?_⟩
  simpa only [mul_comm] using (div_lt_iff₀ hd).mp (hl.trans_le hh)

theorem exists_dense_nonradial_jet_order {K : Type u} [Field K] [CharZero K]
    (X : SmoothProjectiveVariety K) (C : SmoothProjectiveCurve K)
    (f : C.toScheme ⟶ X.toScheme) (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (δ : ℕ) (hδ : 0 < δ) (hV : Nonempty V.1)
    (hA : 0 < (LineBundle.ofModules (fullCurveLine X C f)).degree)
    (hd : 0 < VectorBundle.degree (fullConeVectorBundle X C f)) :
    ∃ b : ℕ, 0 < b ∧
      closure (fullAffineNonradialImage X C f U V hf ha (δ*b) b) = Set.univ := by
  obtain ⟨b,hb,he⟩ := exists_harmonic_parameter δ (fullJetDimension X+1) hδ
    ((LineBundle.ofModules (fullCurveLine X C f)).degree : ℝ)
    (VectorBundle.degree (fullConeVectorBundle X C f) : ℝ) (by exact_mod_cast hd)
  letI : NeZero (δ*b) := ⟨Nat.ne_of_gt (Nat.mul_pos hδ hb)⟩
  refine ⟨b,hb,fullAffineNonradialImage_dense X C f U V hf ha δ b hV hδ hA ?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using he

end
end RationalCurves.JetAlgebra
