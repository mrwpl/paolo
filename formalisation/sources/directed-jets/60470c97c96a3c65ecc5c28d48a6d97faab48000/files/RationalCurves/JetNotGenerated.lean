import RationalCurves.DirectedSlope
import RationalCurves.GeneratedDegree

/-! The twist by a degree-one divisor cannot be generated at any point
for sufficiently large indices along the chosen progression. -/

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
theorem not_generated (L : C.Modules) [L.IsLineBundle]
    (hL : HasCurveModuleDegree (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K) L 1) :
    ∀ᶠ w : ℕ in atTop, ∀ x : C,
      ¬ SpansAt (moduleTensor (P.sections (w*q)) (moduleTensorPower L (w*z))) x := by
  filter_upwards [P.eventual_negative hc hs hx hk p hC D hD t ht q z hq hz] with w hw
  obtain ⟨hr,_,hn⟩ := hw
  intro x g
  exact hn.not_ge (SpansAt.twist_nonnegative (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K)
    hC L hL hr (w*z) g)

end
end RationalCurves.Cone.Data.Plot
