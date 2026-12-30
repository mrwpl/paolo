import RationalCurves.DegreeNegativePower
import RationalCurves.JetFactorization

/-! Version 13, lines 401–411. The degree is computed for the
actual determinant over the entire curve. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.CurveDegree
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4500

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (Cone.overField K X)] [IsIntegral X] {V : X.Modules}
  {i : V ⟶ Tangent.fields (Cone.overField K X)} [V.IsCoherent] [Mono i]
  {d : Cone.Data i} {f : C ⟶ X} [IsIntegral C] [IsNoetherian C]
  {n k : ℕ} [SmoothOfRelativeDimension n (Cone.overField K X)] [NeZero k]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  {c : C} (hx : f c ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V (f c)) k) (hk : 2 ≤ k)
  (p : C ⟶ Spec (CommRingCat.of K)) [Smooth p] [IsProper p] (hC : topologicalKrullDim C ≤ 1)

include hx hc hs hk in
theorem degree_bound :
    let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C,p⟩
    let r := rankAtStalk V (f c)
    let detV := Reflexive.det V r
    ∃ hdet : detV.IsLineBundle, letI := hdet; ∃ b : ℕ, 0 < b ∧ ∀ ℓ ≥ b,
      let m := ℓ*k.factorial
      let s := (Weights.jet k).count (r+1) m
      let D := moduleExteriorPower C (P.sections ℓ) s
      BundleRank (P.sections ℓ) s ∧
      ∃ hD : D.IsLineBundle, letI := hD; deg R hC D ≤
        -(deg R hC ((Scheme.Modules.pullback f).obj detV) *
          ((Weights.jet k).exponent (r+1) m : ℤ)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (overField K X)
  have := isRegular_of_smoothOver (k := K) X (show Smooth (overField K X) from inferInstance)
  have := Omega_isFiniteType (overField K X)
  have := isLocallyFree_omega_of_smooth (overField K X)
  have hd := Reflexive.isLine i hs hx
  obtain ⟨b,hb,h⟩ := P.global_rank hc hx hk p hC
  refine ⟨hd,b,hb,fun ℓ hℓ => ?_⟩
  obtain ⟨he,hr⟩ := h ℓ hℓ
  obtain ⟨hL,_,_,_,_,t,_,_,ht,_⟩ := P.factorization hc hs hx ℓ hk (lt_of_lt_of_le hb hℓ) hr
  exact ⟨hr,hL,pulled (K := K) ⟨C,p⟩ hC _ f (Reflexive.det V (rankAtStalk V (f c))) _ t⟩

end
end RationalCurves.Cone.Data.Plot
