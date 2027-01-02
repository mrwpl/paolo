import RationalCurves.FullCurveRank

/-! The full direct-image target, including singular fibres of
the directed distribution, in expanded geometric form. -/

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
  (hc : CharZero K ∨ IsIso i) {c : C} (hx : f c ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V (f c)) k)
  (ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ)


variable [IsLocallyNoetherian C] [CompactSpace C]
  (p : C ⟶ Spec (CommRingCat.of K)) [Smooth p] (hC : topologicalKrullDim C ≤ 1)

include hx hc p hC hk in
theorem closureDirectImages :
    ∃ N : ℕ, 0 < N ∧ ∀ ℓ ≥ N,
      let m := ℓ * k.factorial
      let t := rankAtStalk V (f c) + 1
      let U := Pfaffian.regular i
      let S := Scheme.weightedSymAlgebra (fun _ : Fin k =>
        copies ((Scheme.Modules.pullback f).obj (Cone.M d.e)) (d.N+1))
      let L := Scheme.relativeProj.twist S (m : ℤ)
      let F := (pushforward P.π).obj ((Scheme.Modules.pullback P.ι).obj L)
      let B := (Scheme.Modules.pullback f).obj
        ((Weights.jet k).weightedSheaf (copies (Cone.M d.e) (d.N+1)) (d.N+1) m)
      let q : B ⟶ F := (Ambient.identify (Cone.M d.e) k (d.N+1) m f).hom ≫
        ProjectiveSections.compare S m ≫ (pushforward (d.projective f k).hom).map
        ((pullbackPushforwardAdjunction P.ι).unit.app L) ≫
        (pushforwardComp P.ι (d.projective f k).hom).hom.app _
      IsIso (ProjectiveSections.compare S m) ∧ Epi q ∧
      F.IsTorsionFree ∧ F.IsLocallyFree ∧ F.IsFiniteType ∧
      (∀ z : C, rankAtStalk F z = Fintype.card ((Weights.jet k).Mon t m)) ∧
      Nonempty (F.restrict (f ⁻¹ᵁ U).ι ≅ (Scheme.Modules.pullback (f ∣_ U)).obj
        (d.cocycle n hc (rankAtStalk V (f c)) k U.ι
          (fun y => regular_data hx y.property) m).sheaf) := by
  obtain ⟨N,hN,h⟩ := P.global_rank hc hx hk p hC
  refine ⟨N,hN,?_⟩
  intro ℓ hℓ
  have hl := lt_of_lt_of_le hN hℓ
  obtain ⟨he,hr⟩ := h ℓ hℓ
  obtain ⟨a,_⟩ := P.regular_comparison hc hx ℓ hk hl
  exact ⟨Ambient.comparison_iso (d.curveLine f) k (d.N+1) (ℓ*k.factorial) hk
    (dvd_mul_left _ _) (Nat.mul_pos hl (Nat.factorial_pos k)),he,
    P.torsion_free ℓ hl,hr.lf,hr.ft,hr.stalk,⟨a⟩⟩

#check @closureDirectImages
#check @Cone.Data.Plot.whole
#check @RelativeSerre.uniform
#check @RelativeSerre.affine_vanishing
#print axioms closureDirectImages
#print axioms WeightedAtlas.mul_chart
#print axioms WeightedAtlas.mul
#print axioms WeightedAtlas.pow
#print axioms Ambient.powers
#print axioms RelativeSerre.basic_onto
#print axioms RelativeSerre.covered
#print axioms RelativeSerre.finite_cover
#print axioms RelativeSerre.twistPull
#print axioms RelativeSerre.affine_vanishing
#print axioms RelativeSerre.lift_on_open
#print axioms RelativeSerre.twisted_lift
#print axioms RelativeSerre.structureMap
#print axioms RelativeSerre.ideal
#print axioms RelativeSerre.sequence
#print axioms RelativeSerre.exactIdeal
#print axioms RelativeSerre.ideal_coherent
#print axioms RelativeSerre.right
#print axioms RelativeSerre.left
#print axioms RelativeSerre.square
#print axioms RelativeSerre.onto
#print axioms RelativeSerre.lift
#print axioms RelativeSerre.uniform
#print axioms Cone.Data.Plot.source_rank
#print axioms Cone.Data.Plot.whole
#print axioms Cone.Data.Plot.global_rank

end
end RationalCurves
