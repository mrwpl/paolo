import RationalCurves.EqualJetKernels

/-! Comparison on the regular open by descent from the two
epimorphisms, with the commuting square of quotient maps. -/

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


variable {d f} {n r k : ℕ} (P Q : d.Plot f n r k)
variable [IsIntegral C] [NeZero k]

variable (ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ)


variable [SmoothOfRelativeDimension n (overField K X)]
  (hc : CharZero K ∨ IsIso i) (l : Y ⟶ X)
  (good : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r)
  (j : T ⟶ C) [IsOpenImmersion j] (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l)

include hk hl in
theorem on_regular :
    ∃ a : (P.sections ℓ).restrict j ≅
        (Scheme.Modules.pullback g).obj (d.directed n hc r k l good (ℓ*k.factorial)),
      (restrictFunctor j).map (P.restrictTensor ℓ) ≫ a.hom =
        d.overOpen n hc r k l good (ℓ*k.factorial) f j g e := by
  have := d.overOpen_epi n hc r k l good (ℓ*k.factorial) f j g e
  refine QuotientBasis.compare (d.freeAt_cover n hc r k l good f j g e)
    ((restrictFunctor j).map (P.restrictTensor ℓ))
    (d.overOpen n hc r k l good (ℓ*k.factorial) f j g e) ?_ ?_
  · rintro B ⟨hb,hn,Q,a⟩
    let R : d.Plot f n r k := ⟨⟨j ''ᵁ B,hb⟩,Q,a,hn⟩
    intro t
    obtain ⟨s,hs⟩ := P.restrictTensor_onto R ℓ hk hl t
    exact ⟨s,hs⟩
  · rintro B ⟨hb,hn,Q,a⟩ s
    let R : d.Plot f n r k := ⟨⟨j ''ᵁ B,hb⟩,Q,a,hn⟩
    exact (P.restrictTensor_zero R ℓ hk hl s).trans
      (d.overOpen_zero n hc r k l good (ℓ*k.factorial) Q f j g e a s).symm

end
end RationalCurves.Cone.Data.Plot
