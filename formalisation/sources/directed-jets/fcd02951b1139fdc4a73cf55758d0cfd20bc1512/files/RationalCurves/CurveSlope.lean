import RationalCurves.CurveOrder

/-! The actual determinant of the direct image has strictly
negative corrected degree along the entire chosen sequence. -/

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

include hx hc hs hk hD ht hq hz in
theorem eventual_negative :
    let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
    ∀ᶠ w : ℕ in atTop,
      let s := (Weights.jet k).count (rankAtStalk V (f c)+1) (w*q*k.factorial)
      let S := P.sections (w*q)
      BundleRank S s ∧
      ∃ hL : (moduleExteriorPower C S s).IsLineBundle, letI := hL; deg R hC (moduleExteriorPower C S s) + (w*z : ℕ) * (s : ℤ) < 0 := by
  let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
  obtain ⟨hd,b,_,h⟩ := P.degree_bound hc hs hx hk p hC
  have e := curveModuleDegree_value_unique R _ (spec R hC
    ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (f c))))) hD
  filter_upwards [Weights.strict_twist k (rankAtStalk V (f c)+1) D t ht q z hq hz,
     eventually_ge_atTop b] with w hw hwb
  obtain ⟨hr,hL,hle⟩ := h (w*q) (hwb.trans (Nat.le_mul_of_pos_right _ hq))
  rw [e] at hle
  exact ⟨hr,hL,hw _ hle⟩

end
end RationalCurves.Cone.Data.Plot
