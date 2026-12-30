import RationalCurves.CurveSlope

/-! For a point of the inverse image of the regular locus, choose
the actual directed-jet closure, with the numerical inequality for
the degrees of its sheaves of sections. -/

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
  (D : ℤ)
  (hD : HasCurveModuleDegree (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K)
    ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (f c)))) D)
  (hd : 0 < D)

include hc hs hx hD hd hC in
theorem choose_sequence :
    let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
    let r := rankAtStalk V (f c) + 1
    let δ := d.system.δ
    ∃ a : ℤ, HasCurveModuleDegree R (d.curveLine f) a ∧ 0 ≤ a ∧
    ∃ b k : ℕ, k = δ*b ∧ 0 < b ∧
    ∃ hk : 2 ≤ k, letI : NeZero k := ⟨by omega⟩; ∃ t : ℚ, 0 < t ∧ (a : ℚ) / b < t ∧
        t < (D : ℚ) * harmonic k / (r * (k : ℚ)) ∧
      ∃ q z : ℕ, 0 < q ∧ 0 < z ∧ ((q * k.factorial : ℕ) : ℚ) * t = z ∧
      ∃ P : d.Plot f n (rankAtStalk V (f c)) k, c ∈ P.site.toOpens ∧
      ∀ᶠ w : ℕ in atTop,
        let s := (Weights.jet k).count r (w*q*k.factorial)
        let S := P.sections (w*q)
        BundleRank S s ∧
        ∃ e : ℤ, HasCurveModuleDegree R (moduleExteriorPower C S s) e ∧
          e + (w*z : ℕ) * (s : ℤ) < 0 := by
  let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
  let a := deg R hC (d.curveLine f)
  have ha : HasCurveModuleDegree R (d.curveLine f) a := spec R hC _
  obtain ⟨b,k,hk,hb,h₂,_,t,ht,ha',ht',q,z,hq,hz,he⟩ := d.choose_jets f (c := c) p hC a D ha hd
  have : NeZero k := ⟨by omega⟩
  obtain ⟨P,hP⟩ := d.plots f n hc k (regular_data hx hx)
  refine ⟨a,ha,d.curveLine_nonnegative f p hC a ha,b,k,hk,hb,h₂,t,ht,ha',ht',q,z,hq,hz,he,P,hP,?_⟩
  filter_upwards [P.eventual_negative hc hs hx h₂ p hC D hD t ht' q z hq he] with w hw
  obtain ⟨hr,hL,hn⟩ := hw
  exact ⟨hr,_,spec R hC (moduleExteriorPower C (P.sections (w*q))
    ((Weights.jet k).count (rankAtStalk V (f c)+1) (w*q*k.factorial))),hn⟩

end
end RationalCurves.Cone.Data
