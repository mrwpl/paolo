import RationalCurves.DirectedSlope

/-! Check the choice for the geometric curve degrees without
abstract degree parameters for the corrected determinants. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection Filter
open RationalCurves.CurveDegree
universe u
namespace RationalCurves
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
  (D : ℤ)
  (hD : HasCurveModuleDegree (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K)
    ((Scheme.Modules.pullback f).obj (moduleSheafDual (moduleSheafDual (moduleExteriorPower X V (rankAtStalk V (f c)))))) D)
  (hd : 0 < D)

include hc hs hx hD hd hC in
theorem negative_slope :
    let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
    let r := rankAtStalk V (f c) + 1
    let δ := d.system.δ
    ∃ a : ℤ, HasCurveModuleDegree R ((Scheme.Modules.pullback f).obj (Cone.M d.e)) a ∧ 0 ≤ a ∧
    ∃ b k : ℕ, k = δ*b ∧ 0 < b ∧
    ∃ hk : 2 ≤ k, letI : NeZero k := ⟨by omega⟩; ∃ t : ℚ, 0 < t ∧ (a : ℚ) / b < t ∧
        t < (D : ℚ) * harmonic k / (r * (k : ℚ)) ∧
      ∃ q z : ℕ, 0 < q ∧ 0 < z ∧ ((q * k.factorial : ℕ) : ℚ) * t = z ∧
      ∃ P : d.Plot f n (rankAtStalk V (f c)) k, c ∈ P.site.toOpens ∧
      ∀ᶠ w : ℕ in atTop,
        let s := (Weights.jet k).count r (w*q*k.factorial)
        let S := (Scheme.Modules.pushforward P.π).obj (P.twistY (w*q))
        S.IsLocallyFree ∧ S.IsFiniteType ∧ (∀ x : C, rankAtStalk S x = s) ∧
        ∃ e : ℤ, HasCurveModuleDegree R (moduleExteriorPower C S s) e ∧
          e + (w*z : ℕ) * (s : ℤ) < 0 := by
  obtain ⟨a,ha,ha',b,k,e,hb,hk,t,ht,h₁,h₂,q,z,hq,hz,hz',P,hP,h⟩ :=
    d.choose_sequence f n hc hs hx p hC D hD hd
  refine ⟨a,ha,ha',b,k,e,hb,hk,t,ht,h₁,h₂,q,z,hq,hz,hz',P,hP,?_⟩
  filter_upwards [h] with w hw
  exact ⟨hw.1.lf,hw.1.ft,hw.1.stalk,hw.2⟩

#check @negative_slope
#print axioms negative_slope
#print axioms Weights.order
#print axioms Weights.clear_twist
#print axioms Weights.strict_twist
#print axioms Cone.Data.curveLine_nonnegative
#print axioms Cone.Data.choose_jets
#print axioms Cone.Data.Plot.eventual_negative
#print axioms Cone.Data.choose_sequence

end
end RationalCurves
