import RationalCurves.TwistOnCurve

/-! The same positive integer multiplier works on every integral
curve in the actual directed closure, for either characteristic case. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3900

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {f : C ⟶ X}
  {n r k : ℕ} (P : d.Plot f n r k) [IsIntegral C] [NeZero k]
  (B : C.Modules) [B.IsLineBundle]

open CurveDegree

theorem uniform_test (hB : IsAmple B)
    (a : ℤ) (b q z : ℕ) (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q)
    (t : ℚ) (ht : (a : ℚ) / b < t) (e : ((q*k.factorial : ℕ) : ℚ)*t = z) :
    ∃ w m : ℕ, 0 < m ∧ IsAmple (P.largeTwist B w) ∧
    ∀ (R : AlgebraicGeometry.Proj.SchemeOver K) [IsIntegral R.scheme]
      [IsNoetherian R.scheme] [IsProper R.toBase] (hR : topologicalKrullDim R.scheme ≤ 1)
      (j : R.scheme ⟶ P.total) [IsClosedImmersion j],
    m * along R hR j (P.twistLine B q z) < along R hR j (P.largeTwist B w) →
    (b : ℤ) * along R hR j P.ampleOver + k.factorial*a*along R hR (j ≫ P.π) B < 0 ∧
      0 < along R hR (j ≫ P.π) B ∧ along R hR j P.ampleOver < 0 := by
  obtain ⟨w₀,hw₀⟩ := P.eventually_ample B hB
  obtain ⟨w,hw,h₁,h₂⟩ := Positivity.large a b k q z w₀ hb hq
  let m : ℤ := b*w - k.factorial*a
  have hm : 0 < m := sub_pos.mpr h₂
  refine ⟨w,m.toNat,by omega,hw₀ w hw,?_⟩
  intro R _ _ _ hR j _ h
  have hd := along_ample R hR j _ (hw₀ w hw)
  unfold largeTwist at h hd
  unfold twistLine Fibre.rationalLine at h
  rw [along_tensor,along_pow,along_comp R hR j P.π B] at hd
  rw [Int.toNat_of_nonneg hm.le,along_tensor,along_pow,along_pow,along_comp R hR j P.π B,
    along_tensor,along_pow,along_comp R hR j P.π B] at h
  exact Positivity.lower_slope a b k q z w _ _ hb ha
    (Positivity.gap a b k q z t hb hq ht e) h₁ h₂ hd h

end
end RationalCurves.Cone.Data.Plot
