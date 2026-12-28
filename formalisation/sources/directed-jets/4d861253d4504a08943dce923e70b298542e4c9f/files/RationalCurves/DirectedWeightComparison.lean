import RationalCurves.DirectedSheafDeterminant

/-! Version 13, lines 343–359. Recover explicitly the intermediate
determinant of weighted polynomials on E. The comparison with det V
already used in the extension proof is precisely the composite. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i)

open Jets

namespace Data
variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (r k : ℕ) [NeZero k]
variable (m : ℕ) {U : X.Opens}

def compare_weighted (h : U ≤ Pfaffian.splitOpen i r) :
    moduleExteriorPower U.toScheme (d.directed_open n hc r k m h) ((Weights.jet k).count (r+1) m) ≅
    moduleExteriorPower U.toScheme
      ((Weights.jet k).weightedSheaf (extension d.equations i U) (r+1) m)
      ((Weights.jet k).count (r+1) m) :=
  let a := Pfaffian.pulledRank (i := i) (r := r) U.ι (fun x => h x.property)
  d.directed_det n hc r k U.ι (fun x => h x.property) m ≪≫
    ((Weights.jet k).sheafDeterminant m (extension_rank d.equations i a)).symm

theorem open_det_factors (h : U ≤ Pfaffian.splitOpen i r) :
    let a := Pfaffian.pulledRank (i := i) (r := r) U.ι (fun x => h x.property)
    d.compare_weighted n hc r k m h ≪≫
      (sequenceOver d.equations i a).weighted a (Weights.jet k) m =
      d.open_det n hc r k m h := by
  dsimp only [compare_weighted, Radial.Sequence.weighted, open_det]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]

end Data
end Cone
end
end RationalCurves
