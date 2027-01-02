import RationalCurves.AmpleContradiction

/-! Numerical choice and Serre contradiction together on the actual
model of directed jets through a point in the regular locus. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000
set_option maxRecDepth 4600

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [Smooth (Cone.overField K X)] [IsIntegral X]
  {V : X.Modules} {i : V ⟶ Tangent.fields (Cone.overField K X)}
  [V.IsCoherent] [Mono i] (d : Cone.Data i) (C : SmoothProjectiveCurve K)
  (f : C.carrier ⟶ X) (n : ℕ) [SmoothOfRelativeDimension n (Cone.overField K X)]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  (c : C.carrier) (hclosed : IsClosed ({c} : Set C.carrier)) (hx : f c ∈ Pfaffian.regular i)
  (D : ℤ)
  (hD : HasCurveModuleDegree (⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩ :
    AlgebraicGeometry.Proj.SchemeOver K)
    ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (f c)))) D)
  (hd : 0 < D)

include hc hs hclosed hx hD hd in
theorem nonample_slope :
    letI : IsIntegral C.carrier := C.isIntegral
    let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩
    let r := rankAtStalk V (f c) + 1
    ∃ a : ℤ, HasCurveModuleDegree R (d.curveLine f) a ∧ 0 ≤ a ∧
    ∃ b k : ℕ, k = d.system.δ*b ∧ 0 < b ∧
    ∃ hk : 2 ≤ k, letI : NeZero k := ⟨by omega⟩; ∃ t : ℚ, 0 < t ∧ (a : ℚ) / b < t ∧
        t < (D : ℚ) * harmonic k / (r * (k : ℚ)) ∧
      ∃ q z : ℕ, 0 < q ∧ 0 < z ∧ ((q * k.factorial : ℕ) : ℚ) * t = z ∧
      ∃ P : d.Plot f n (rankAtStalk V (f c)) k, c ∈ P.site.toOpens ∧
        ¬ IsAmple (P.twistLine (Point.line C c) q z) := by
  letI : IsIntegral C.carrier := C.isIntegral
  let p := C.carrier ↘ Spec (CommRingCat.of K)
  have : IsProper p := IsProjectiveOver.isProper C.projective
  have : Smooth p := C.smooth
  have : IsNoetherian C.carrier := properFieldScheme_isNoetherian p
  have hC : topologicalKrullDim C.carrier ≤ 1 := le_of_eq C.dim_one
  obtain ⟨a,ha,ha',b,k,hk,hb,h₂,t,ht,ha'',ht',q,z,hq,hz,he,P,hP,_⟩ :=
    d.choose_sequence f n hc hs hx p hC D hD hd
  letI : NeZero k := ⟨by omega⟩
  have := Point.invertible C c hclosed
  exact ⟨a,ha,ha',b,k,hk,hb,h₂,t,ht,ha'',ht',q,z,hq,hz,he,P,hP,
    P.not_ample hc hs hx h₂ p hC D hD t ht' q z hq he _ (Point.degree C c hclosed)
      hclosed (Point.proper_point C c hclosed)⟩

end
end RationalCurves.Cone.Data
