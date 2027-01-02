import RationalCurves.UniformJetQuotient
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.LocallyFreeRankConstantConnected

/-! The monomial count computes the rank on the whole curve.
Use torsion freeness, coherence of the quotient and smoothness
before invoking connectedness. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C Y T : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)



variable {d f} [PreirreducibleSpace X] [IsIntegral C]
  {n k : ℕ} [SmoothOfRelativeDimension n (overField K X)] [NeZero k]
  (hc : CharZero K ∨ IsIso i) {c : C} (hx : f c ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V (f c)) k)
  (ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ)


variable [IsLocallyNoetherian C] [CompactSpace C]
  (p : C ⟶ Spec (CommRingCat.of K)) [Smooth p] (hC : topologicalKrullDim C ≤ 1)

include hx hc p hC hk in
theorem global_rank :
    ∃ b : ℕ, 0 < b ∧ ∀ ℓ ≥ b, Epi (P.restrictTensor ℓ) ∧
      BundleRank (P.sections ℓ)
        ((Weights.jet k).count (rankAtStalk V (f c)+1) (ℓ*k.factorial)) := by
  obtain ⟨N,hpos,hN⟩ := P.whole hk
  refine ⟨N,hpos,?_⟩
  intro ℓ hℓ
  have hl := lt_of_lt_of_le hpos hℓ
  have he := hN ℓ hℓ
  have hr := source_rank d f k (ℓ*k.factorial)
  have := hr.lf
  have := hr.ft
  have : ((Scheme.Modules.pullback f).obj (d.tensors k (ℓ*k.factorial))).IsCoherent :=
    isCoherent_of_isLocallyFree _
  have := P.free_of_cover ℓ p hC hl (P.restrictTensor ℓ)
  have := P.coherent_of_cover ℓ hl (P.restrictTensor ℓ)
  have : (P.sections ℓ).IsFiniteType := IsCoherent.finiteType
  refine ⟨he,ofStalkRank fun y => ?_⟩
  let U := f ⁻¹ᵁ Pfaffian.regular i
  let t : U.toScheme := ⟨c,hx⟩
  have ha := (P.rank_on_regular hc hx ℓ hk hl).stalk t
  have hb := (isLocallyFree_pullback U.ι (P.sections ℓ)).2 t
  let a := (restrictFunctorIsoPullback U.ι).app (P.sections ℓ)
  exact (rankAtStalk_eq_of_connected (P.sections ℓ) y c).trans
    (hb.symm.trans ((rankAtStalk_of_iso a t).symm.trans ha))

end
end RationalCurves.Cone.Data.Plot
