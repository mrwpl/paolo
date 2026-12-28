import RationalCurves.JetDegree

/-! Independent degree statement in terms of Cartier presentations,
without the chosen degree function or a new determinant convention. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000
set_option maxRecDepth 4800

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (Cone.overField K X)] [IsIntegral X] {V : X.Modules}
  {i : V ⟶ Tangent.fields (Cone.overField K X)} [V.IsCoherent] [Mono i]
  {d : Cone.Data i} {f : C ⟶ X} [IsIntegral C] [IsNoetherian C]
  {n k : ℕ} [SmoothOfRelativeDimension n (Cone.overField K X)] [NeZero k]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  {c : C} (hx : f c ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V (f c)) k) (hk : 2 ≤ k)
  (p : C ⟶ Spec (CommRingCat.of K)) [Smooth p] [IsProper p] (hC : topologicalKrullDim C ≤ 1)

include hx hc hs hk hC in
theorem closure_degree_bound :
    let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
    let r := rankAtStalk V (f c)
    ∃ d₀ : ℤ, HasCurveModuleDegree R ((Scheme.Modules.pullback f).obj
      (moduleSheafDual (moduleSheafDual (moduleExteriorPower X V r)))) d₀ ∧
    ∃ b : ℕ, 0 < b ∧ ∀ ℓ ≥ b,
      let m := ℓ*k.factorial
      let s := (Weights.jet k).count (r+1) m
      let S := (Scheme.Modules.pushforward P.π).obj (P.twistY ℓ)
      S.IsLocallyFree ∧ S.IsFiniteType ∧ (∀ x : C, rankAtStalk S x = s) ∧
      ∃ δ : ℤ, HasCurveModuleDegree R (moduleExteriorPower C S s) δ ∧
        δ ≤ -(d₀ * ((Weights.jet k).exponent (r+1) m : ℤ)) := by
  let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
  obtain ⟨hdet,b,hb,h⟩ := P.degree_bound hc hs hx hk p hC
  refine ⟨_,CurveDegree.spec R hC ((Scheme.Modules.pullback f).obj
    (Reflexive.det V (rankAtStalk V (f c)))),b,hb,fun ℓ hℓ => ?_⟩
  obtain ⟨r,hL,hle⟩ := h ℓ hℓ
  exact ⟨r.lf,r.ft,r.stalk,_,CurveDegree.spec R hC
    (moduleExteriorPower C (P.sections ℓ)
      ((Weights.jet k).count (rankAtStalk V (f c)+1) (ℓ*k.factorial))),hle⟩

#check @closure_degree_bound
#print axioms closure_degree_bound
#print axioms CurveDegree.generator_ne_zero
#print axioms CurveDegree.product_divisor
#print axioms CurveDegree.rank
#print axioms CurveDegree.deg
#print axioms CurveDegree.spec
#print axioms CurveDegree.congr
#print axioms CurveDegree.presentation
#print axioms CurveDegree.value
#print axioms CurveDegree.coeff
#print axioms CurveDegree.add
#print axioms CurveDegree.unit_zero
#print axioms CurveDegree.dual_degree
#print axioms CurveDegree.power
#print axioms CurveDegree.negative
#print axioms CurveDegree.germ_nonzero
#print axioms CurveDegree.nonnegative
#print axioms CurveDegree.monotone
#print axioms CurveDegree.pulled
#print axioms Cone.Data.Plot.degree_bound

end
end RationalCurves
