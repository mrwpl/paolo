import RationalCurves.DirectedPolarization
import RationalCurves.ScalarTwist

/-! Version 13, lines 422–433. Use the scalar comparison for
one and the same power supplied by Serre generation on the actual fibre. -/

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
theorem not_ample_from_scalars (B : C.Modules) [B.IsLineBundle]
    (hB : HasCurveModuleDegree (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K) B 1)
    [(Point.I c).IsLineBundle] (hclosed : IsClosed ({c} : Set C)) (hne : ∃ y : C, y ≠ c) :
    ¬ IsAmple (P.twistLine B q z) := by
  intro amp
  have := P.twistLine_isLine B q z
  have hg := Fibre.generation_twist P.π (P.π ≫ p) c hclosed hne _ amp
  let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
  obtain ⟨hd,b,_,h⟩ := P.degree_bound hc hs hx hk p hC
  have e := curveModuleDegree_value_unique R _ (spec R hC
    ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (f c))))) hD
  have hsign := Weights.scalar_strict_twist k (rankAtStalk V (f c)+1) D t ht q z hq hz
  obtain ⟨w,hw,hgen,hsign',hwb⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hg.and (hsign.and (eventually_ge_atTop b)))).exists
  obtain ⟨hr,hL,hle⟩ := h (w*q) (hwb.trans (Nat.le_mul_of_pos_right _ hq))
  rw [e] at hle
  have hneg := hsign' _ hle
  have hY := P.twistY_line (w*q) (Nat.mul_pos hw hq)
  have hft := (Twist.rank (L := moduleTensorPower B (w*z)) hr).ft
  have hspan := hgen (P.twistY (w*q)) (moduleTensorPower B (w*z))
    hY inferInstance (P.progression B q z w) hft
  exact hneg.not_ge (SpansAt.twist_nonnegative R hC B hB hr (w*z) hspan)

end
end RationalCurves.Cone.Data.Plot
