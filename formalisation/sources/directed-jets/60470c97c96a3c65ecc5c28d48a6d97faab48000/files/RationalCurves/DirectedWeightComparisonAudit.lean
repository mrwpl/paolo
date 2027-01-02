import RationalCurves.DirectedWeightComparison

/-! Identify the middle determinant on the whole regular locus
and check that the comparison used in the proof factors through it. -/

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
  [V.IsCoherent] [Mono i] (d : Data i)

variable [PreirreducibleSpace X] (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (k : ℕ) [NeZero k] (m : ℕ)
    {x : X} (hx : x ∈ Pfaffian.regular i)

def compare_weighted_expanded :
    let U := Pfaffian.regular i
    let Y := U.toScheme
    let r := rankAtStalk V x
    let W := Weights.jet k
    let E := (Scheme.Modules.pullback (U.ι ≫ seed d.equations)).obj (upstairs d.equations i)
    let D := d.cocycle n hc r k U.ι (fun y => Data.regular_data hx y.property) m
    let F := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
    F.obj (moduleExteriorPresheaf Y (F.obj D.system).val (Fintype.card (W.Mon (r+1) m))) ≅
    F.obj (moduleExteriorPresheaf Y (F.obj (W.tensorPresheaf E (r+1) m)).val
      (Fintype.card (W.Mon (r+1) m))) :=
  d.compare_weighted n hc _ k m (Data.regular_data hx)

theorem regular_det_factors :
    let U := Pfaffian.regular i
    let a := Pfaffian.pulledRank (i := i) (r := rankAtStalk V x) U.ι
      (fun y => Data.regular_data hx y.property)
    compare_weighted_expanded d n hc k m hx ≪≫
      extension_weighted d.equations i a (Weights.jet k) m = d.regular_det n hc k m hx :=
  d.open_det_factors n hc _ k m (Data.regular_data hx)

#check compare_weighted_expanded
#check regular_det_factors
#print axioms Cone.Data.compare_weighted
#print axioms Cone.Data.open_det_factors
#print axioms compare_weighted_expanded
#print axioms regular_det_factors

end
end RationalCurves
