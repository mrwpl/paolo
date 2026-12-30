import RationalCurves.RegularCharts

/-! Expansion of the regular open using only local bases and retractions
of the actual inclusion, and its rank read from a single stalk. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X : Scheme.{u}} {T V : X.Modules}
  (i : V ⟶ dualSheaf T)

theorem regular_checked [T.IsLocallyFree] [T.IsFiniteType] (x : X) :
    x ∈ regular i ↔ ∃ (A : X.Opens) (_ : x ∈ A) (r : ℕ),
      Nonempty (BundleFrame V A (Fin r)) ∧ ∀ B : X.Opens, B ≤ A →
        ∃ π : Γ(dualSheaf T,B) →ₗ[Γ(X,B)] Γ(V,B), ∀ v, π (i.app B v) = v :=
  regular_iff

theorem regular_rank_checked [PreirreducibleSpace X] (x : X) (hx : x ∈ regular i) :
    let F := (Scheme.Modules.pullback (regular i).ι).obj V
    F.IsLocallyFree ∧ F.IsFiniteType ∧
      ∀ y : (regular i).toScheme, rankAtStalk F y = rankAtStalk V x :=
  bundleRank_iff.mp (regular_rank i x hx)

#check @regular_checked
#check @regular_rank_checked
#check @Pfaffian.affine_cover
#print axioms BundleFrame.covector
#print axioms BundleFrame.coordinate
#print axioms BundleFrame.covector_duality
#print axioms BundleFrame.pairing
#print axioms BundleFrame.pairingAt
#print axioms BundleFrame.covector_expansion
#print axioms BundleFrame.represent
#print axioms Pfaffian.SplitsOn
#print axioms Pfaffian.of_split
#print axioms Pfaffian.SplitFrame.project
#print axioms Pfaffian.SplitFrame.split
#print axioms Pfaffian.splitFrame_iff
#print axioms Pfaffian.SplitFrame.restrict
#print axioms Pfaffian.splitOpen
#print axioms Pfaffian.regular
#print axioms Pfaffian.mem_split
#print axioms Pfaffian.split_le
#print axioms Pfaffian.regular_iff
#print axioms Pfaffian.stalk_on_split
#print axioms Pfaffian.rank_unique
#print axioms Pfaffian.regular_eq
#print axioms Pfaffian.pulledRank
#print axioms Pfaffian.regular_rank
#print axioms Pfaffian.shrink_ambient
#print axioms Pfaffian.affine_cover
#print axioms regular_checked
#print axioms regular_rank_checked

end
end RationalCurves
