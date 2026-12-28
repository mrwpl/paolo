import RationalCurves.RegularComparison
import RationalCurves.DirectedSheafDeterminant

/-! The identification of the direct image on the inverse
image of the regular open with the pullback of the directed
jet sheaf. It carries the specified restriction map to the
pullback of the quotient map. -/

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
  (hc : CharZero K ∨ IsIso i) {x : X} (hx : x ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V x) k)
  (ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ)

include hk hl in
theorem regular_comparison :
    let U := Pfaffian.regular i
    let m := ℓ*k.factorial
    let j := (f ⁻¹ᵁ U).ι
    ∃ a : (P.sections ℓ).restrict j ≅
        (Scheme.Modules.pullback (f ∣_ U)).obj (d.regular_directed n hc k m hx),
      (restrictFunctor j).map (P.restrictTensor ℓ) ≫ a.hom =
        d.overOpen n hc (rankAtStalk V x) k U.ι (fun y => regular_data hx y.property)
          m f j (f ∣_ U) (morphismRestrict_ι f U).symm :=
  P.on_regular ℓ hk hl hc (Pfaffian.regular i).ι (fun y => regular_data hx y.property)
    _ _ (morphismRestrict_ι f _).symm

include hk hl hx hc in
theorem rank_on_regular :
    BundleRank ((P.sections ℓ).restrict (f ⁻¹ᵁ Pfaffian.regular i).ι)
      ((Weights.jet k).count (rankAtStalk V x+1) (ℓ*k.factorial)) := by
  obtain ⟨a,_⟩ := P.regular_comparison hc hx ℓ hk hl
  have h := (d.directed_rank n hc (rankAtStalk V x) k (Pfaffian.regular i).ι
    (fun y => regular_data hx y.property) (ℓ*k.factorial)).pull (f ∣_ Pfaffian.regular i)
  exact bundleRank_iff.mpr ⟨isLocallyFree_of_iso a.symm h.lf,
    isFiniteType_of_iso a.symm h.ft,fun y => (rankAtStalk_of_iso a y).trans (h.stalk y)⟩

end
end RationalCurves.Cone.Data.Plot
