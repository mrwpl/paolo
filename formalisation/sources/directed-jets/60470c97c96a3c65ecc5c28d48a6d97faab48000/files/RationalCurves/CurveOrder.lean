import RationalCurves.JetDegree
import RationalCurves.IntegralJetTwists

/-! Make the harmonic choice with actual geometric data. No
ampleness of the pulled-back tangent distribution is needed. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection Filter
open RationalCurves.CurveDegree
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (Cone.overField K X)] [IsIntegral X] {V : X.Modules}
  {i : V ⟶ Tangent.fields (Cone.overField K X)} [V.IsCoherent] [Mono i]
  (d : Cone.Data i) (f : C ⟶ X) [IsIntegral C] [IsNoetherian C]
  (n : ℕ) [SmoothOfRelativeDimension n (Cone.overField K X)]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  {c : C} (hx : f c ∈ Pfaffian.regular i)
  (p : C ⟶ Spec (CommRingCat.of K)) [Smooth p] [IsProper p] (hC : topologicalKrullDim C ≤ 1)
  (a D : ℤ)
  (ha : HasCurveModuleDegree (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K) (d.curveLine f) a)

include hC ha in
theorem curveLine_nonnegative : 0 ≤ a := by
  let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
  let x := genericPoint C
  obtain ⟨u,hu⟩ := coordinates_nonzero d.e (f x)
  have he : sectionPullbackAlong f (coordinate d.e u) ≠ 0 :=
    fun e => hu (isZeroAt_of_sectionPullbackAlong_eq_zero f (M d.e) (coordinate d.e u) x e)
  rw [← curveModuleDegree_value_unique R _ (spec R hC (d.curveLine f)) ha]
  exact nonnegative R hC (d.curveLine f) _ he

include hC ha in
theorem choose_jets (hd : 0 < D) :
    let r := rankAtStalk V (f c) + 1
    let δ := d.system.δ
    ∃ b k : ℕ, k = δ*b ∧ 0 < b ∧ 2 ≤ k ∧
      (r : ℚ) * δ * a < (D : ℚ) * harmonic k ∧
      ∃ t : ℚ, 0 < t ∧ (a : ℚ) / b < t ∧
        t < (D : ℚ) * harmonic k / (r * (k : ℚ)) ∧
        ∃ q z : ℕ, 0 < q ∧ 0 < z ∧ ((q * k.factorial : ℕ) : ℚ) * t = z := by
  have aa := d.curveLine_nonnegative f p hC a ha
  obtain ⟨b,hb,hk,h,t,ht,ht₁,ht₂⟩ :=
    Weights.order (rankAtStalk V (f c)+1) d.system.δ (Nat.succ_pos _)
      d.system.pos a D aa hd
  exact ⟨b,d.system.δ*b,rfl,hb,hk,h,t,ht,ht₁,ht₂,Weights.clear_twist _ t ht⟩

end
end RationalCurves.Cone.Data
