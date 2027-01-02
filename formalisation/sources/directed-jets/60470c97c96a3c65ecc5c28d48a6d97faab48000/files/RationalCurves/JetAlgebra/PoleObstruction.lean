import RationalCurves.JetAlgebra.PoleSums

/-! The scalar limit contradiction. Its inequality hypothesis must later
be derived by summing the actual double-filtration degree estimates. -/

open Filter Topology
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem pole_obstruction (k r b : ℕ) (a d M : ℝ)
    (H : ∀ z : ℝ, 0 < z → z < 1 →
      -(a/(b+1)) * r * rankPole k z - 2*a*M ≤ -d * degreePole k z) :
    d * (harmonic k : ℝ) ≤ (a/(b+1)) * r * k := by
  have hid : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun z : ℝ => 1-z) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub hid :
      Tendsto (fun z : ℝ => 1-z) (𝓝[<] 1) (𝓝 (1-1)))
  have lo := ((rankPole_limit k).const_mul (-(a/(b+1))*r)).sub
    (hzero.const_mul (2*a*M))
  have hi := (degreePole_limit k).const_mul (-d)
  have h := le_of_tendsto_of_tendsto lo hi (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    have t := mul_le_mul_of_nonneg_left (H z hz.1 hz.2) (sub_nonneg.mpr hz.2.le)
    convert t using 1 <;> ring)
  simp only [mul_zero, sub_zero] at h
  nlinarith only [h]

theorem harmonic_contradiction (r δ b : ℕ) (a d M : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hδ : 0 < δ)
    (hlarge : a * r * δ < d * (harmonic (δ*b) : ℝ))
    (H : ∀ z : ℝ, 0 < z → z < 1 →
      -(a/(b+1)) * r * rankPole (δ*b) z - 2*a*M ≤ -d * degreePole (δ*b) z) : False := by
  have h := pole_obstruction (δ*b) r b a d M H
  have hb : (b : ℝ)/(b+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hp : 0 < a * r * δ := by positivity
  have hs := mul_lt_mul_of_pos_left hb hp
  have he : (a/(b+1)) * r * ((δ*b : ℕ) : ℝ) = a*r*δ*((b : ℝ)/(b+1)) := by
    push_cast
    ring
  rw [he] at h
  nlinarith only [h,hs,hlarge]

end
end RationalCurves.JetAlgebra
