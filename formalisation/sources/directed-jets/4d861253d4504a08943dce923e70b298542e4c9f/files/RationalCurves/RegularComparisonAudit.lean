import RationalCurves.RegularJetSheaf

/-! Expanded geometric direct image and rank on the regular open. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
open Cone Cone.Data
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
  (hc : CharZero K ∨ IsIso i) {x : X} (hx : x ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V x) k)
  (ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ)

include hk hl in
theorem regular_jet_comparison :
    let U := Pfaffian.regular i
    let j := (f ⁻¹ᵁ U).ι
    let m := ℓ*k.factorial
    let S := Scheme.weightedSymAlgebra (fun _ : Fin k =>
      copies ((Scheme.Modules.pullback f).obj (Cone.M d.e)) (d.N+1))
    let F := (pushforward P.π).obj
      ((Scheme.Modules.pullback P.ι).obj (Scheme.relativeProj.twist S (m : ℤ)))
    let D := (d.cocycle n hc (rankAtStalk V x) k U.ι
      (fun y => regular_data hx y.property) m).sheaf
    (∃ a : F.restrict j ≅ (Scheme.Modules.pullback (f ∣_ U)).obj D,
      (restrictFunctor j).map
        ((Ambient.identify (Cone.M d.e) k (d.N+1) m f).hom ≫ P.restriction ℓ) ≫ a.hom =
        ((restrictFunctorIsoPullback j).app _).hom ≫
          (BaseSquare.carry f j U.ι (f ∣_ U) (morphismRestrict_ι f U).symm
            (Ambient.tensors (Cone.M d.e) k (d.N+1) m)).hom ≫
          (Scheme.Modules.pullback (f ∣_ U)).map
            (d.projection n hc (rankAtStalk V x) k U.ι (fun y => regular_data hx y.property) m)) ∧
    ∀ t : (f ⁻¹ᵁ U).toScheme, ∃ B : (f ⁻¹ᵁ U).toScheme.Opens, t ∈ B ∧
      Nonempty (BundleFrame (F.restrict j) B
        (Fin (Fintype.card ((Weights.jet k).Mon (rankAtStalk V x + 1) m)))) :=
  ⟨P.regular_comparison hc hx ℓ hk hl,P.rank_on_regular hc hx ℓ hk hl⟩

#check @regular_jet_comparison
#check @Cone.Data.Plot.on_regular
#print axioms regular_jet_comparison
#print axioms QuotientBasis.zero
#print axioms QuotientBasis.epi
#print axioms QuotientBasis.annihilates
#print axioms QuotientBasis.compare
#print axioms Cone.Data.freeAt
#print axioms Cone.Data.freeAt_cover
#print axioms Cone.Data.Plot.restrictTensor
#print axioms Cone.Data.Plot.restrictTensor_onto
#print axioms Cone.Data.Plot.restrictTensor_zero
#print axioms Cone.Data.Plot.on_regular
#print axioms Cone.Data.Plot.regular_comparison
#print axioms Cone.Data.Plot.rank_on_regular

end
end RationalCurves
