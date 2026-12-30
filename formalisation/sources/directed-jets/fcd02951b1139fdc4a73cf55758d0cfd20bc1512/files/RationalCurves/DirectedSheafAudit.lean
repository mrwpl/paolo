import RationalCurves.DirectedSheafDeterminant

/-! Expanded check of the actual sheaf isomorphism on the regular
open. The exponent is the sum over the monomials, including in weight
zero. No triviality of the original distribution is assumed. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

open Jets Cone
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r : ℕ}



variable [PreirreducibleSpace X] (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (k : ℕ) [NeZero k] (m : ℕ)
    {x : X} (hx : x ∈ Pfaffian.regular i)

theorem directed_rank_checked :
    let U := Pfaffian.regular i
    let s := rankAtStalk V x + 1
    ∀ y : U.toScheme, ∃ B : U.toScheme.Opens, y ∈ B ∧
      Nonempty (BundleFrame (d.regular_directed n hc k m hx) B
        (Fin (Fintype.card ((Weights.jet k).Mon s m)))) :=
  d.directed_rank n hc (rankAtStalk V x) k (Pfaffian.regular i).ι
    (fun y => Data.regular_data hx y.property) m

def directed_det_checked :
    let U := Pfaffian.regular i
    let Y := U.toScheme
    let T := (Scheme.Modules.pullback U.ι).obj V
    let r := rankAtStalk V x
    let W := Weights.jet k
    let D := d.cocycle n hc r k U.ι (fun y => Data.regular_data hx y.property) m
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
      (moduleExteriorPresheaf Y
        ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
          D.system).val (Fintype.card (W.Mon (r+1) m))) ≅
    moduleTensorPower
      ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
        (moduleDualPresheaf
          ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
            (moduleExteriorPresheaf Y T.val r))))
      (∑ M : W.Mon (r+1) m, ∑ q : Fin k, M.exp (q, (0 : Fin (r+1)))) :=
  d.regular_det n hc k m hx

#check @Cone.Data.Param.factor_det
#check @Cone.Data.directed_det
#check @directed_det_checked
#print axioms directed_rank_checked
#print axioms directed_det_checked
#print axioms WeightCocycle.Good
#print axioms WeightCocycle.Good.down
#print axioms WeightCocycle.reexpress
#print axioms WeightCocycle.restrictPiece
#print axioms WeightCocycle.stay
#print axioms WeightCocycle.twice
#print axioms WeightCocycle.Value
#print axioms WeightCocycle.res
#print axioms WeightCocycle.res_apply
#print axioms WeightCocycle.res_id
#print axioms WeightCocycle.res_comp
#print axioms WeightCocycle.system
#print axioms WeightCocycle.sheaf
#print axioms WeightCocycle.read
#print axioms WeightCocycle.display
#print axioms WeightCocycle.display_change
#print axioms WeightCocycle.display_res
#print axioms WeightCocycle.chart
#print axioms WeightCocycle.realize
#print axioms WeightCocycle.realize_res
#print axioms WeightCocycle.realize_change
#print axioms WeightCocycle.frame
#print axioms WeightCocycle.rank
#print axioms WeightCocycle.matrix_change
#print axioms WeightCocycle.det_change
#print axioms WeightCocycle.localLine
#print axioms WeightCocycle.Matching
#print axioms WeightCocycle.localLine_eq
#print axioms WeightCocycle.comparison
#print axioms WeightCocycle.determinant
#print axioms Cone.Data.atlas
#print axioms Cone.Data.cocycle
#print axioms Cone.Data.directed
#print axioms Cone.Data.directed_rank
#print axioms Cone.Data.direction
#print axioms Cone.Data.directed_det
#print axioms Cone.Data.directed_open
#print axioms Cone.Data.open_det
#print axioms Cone.Data.regular_data
#print axioms Cone.Data.regular_directed
#print axioms Cone.Data.regular_det

end
end RationalCurves
