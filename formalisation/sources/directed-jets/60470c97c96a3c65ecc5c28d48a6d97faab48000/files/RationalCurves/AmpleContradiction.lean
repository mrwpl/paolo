import RationalCurves.DirectedPolarization

/-! Version 13, lines 422–433. Compare positive and negative
consequences of ampleness for exactly the same twist. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection Filter
open RationalCurves.CurveDegree
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (Cone.overField K X)] [IsIntegral X] {V : X.Modules}
  {i : V ⟶ Tangent.fields (Cone.overField K X)} [V.IsCoherent] [Mono i]
  {d : Cone.Data i} {f : C ⟶ X} [IsIntegral C] [IsNoetherian C]
  {n k : ℕ} [SmoothOfRelativeDimension n (Cone.overField K X)] [NeZero k]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  {c : C} (hx : f c ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V (f c)) k) (hk : 2 ≤ k)
  (p : C ⟶ Spec (CommRingCat.of K)) [Smooth p] [IsProper p] (hC : topologicalKrullDim C ≤ 1)
  (D : ℤ)
  (hD : HasCurveModuleDegree (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K)
    ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (f c)))) D)
  (t : ℚ)
  (ht : t < D * harmonic k / ((rankAtStalk V (f c) + 1 : ℕ) * (k : ℚ)))
  (q z : ℕ) (hq : 0 < q) (hz : ((q * k.factorial : ℕ) : ℚ) * t = z)

include hx hc hs hk hD ht hq hz hC in
theorem not_ample (B : C.Modules) [B.IsLineBundle]
    (hB : HasCurveModuleDegree (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K) B 1)
    [(Point.I c).IsLineBundle] (hclosed : IsClosed ({c} : Set C)) (hne : ∃ y : C, y ≠ c) :
    ¬ IsAmple (P.twistLine B q z) := by
  intro amp
  have := P.twistLine_isLine B q z
  have hg := Fibre.generation_twist P.π (P.π ≫ p) c hclosed hne _ amp
  have hn := P.not_generated hc hs hx hk p hC D hD t ht q z hq hz B hB
  have hr := P.eventual_negative hc hs hx hk p hC D hD t ht q z hq hz
  obtain ⟨w,hw,hg',hn',hr',_⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hg.and (hn.and hr))).exists
  have hL := P.twistY_line (w*q) (Nat.mul_pos hw hq)
  have hft := (Twist.rank (L := moduleTensorPower B (w*z)) hr').ft
  exact hn' c (hg' (P.twistY (w*q)) (moduleTensorPower B (w*z))
    hL inferInstance (P.progression B q z w) hft)

end
end RationalCurves.Cone.Data.Plot
