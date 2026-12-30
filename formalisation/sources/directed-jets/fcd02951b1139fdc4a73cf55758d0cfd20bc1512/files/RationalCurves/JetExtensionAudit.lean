import RationalCurves.JetDeterminantExtension

/-! Expand the determinant line, the quotient map and the comparison
of the pullback of the unique extension on every regular chart. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Cone
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] [IsIntegral X] {V : X.Modules}
  {i : V ⟶ Tangent.fields (overField K X)} [V.IsCoherent] [Mono i] (d : Data i)
  (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
  (hc : CharZero K ∨ IsIso i) (k : ℕ) [NeZero k] (m : ℕ)
  (hs : (cokernel i).IsTorsionFree) {x : X} (hx : x ∈ Pfaffian.regular i)


include hs in
theorem jet_extension :
    let U := Pfaffian.regular i
    let r := rankAtStalk V x
    let s := (Weights.jet k).count (r+1) m
    let L := moduleTensorPower
      (moduleSheafDual (moduleSheafDual (moduleSheafDual (moduleExteriorPower X V r))))
      ((Weights.jet k).exponent (r+1) m)
    let π := d.projection n hc r k U.ι (fun y => Data.regular_data hx y.property) m
    ∃ a : moduleExteriorPower U.toScheme (d.regular_directed n hc k m hx) s ≅
        (Scheme.Modules.pullback U.ι).obj L,
      ∃! φ : moduleExteriorPower X (d.tensors k m) s ⟶ L,
        (Scheme.Modules.pullback U.ι).map φ =
          (moduleExteriorPullbackIso U.ι (d.tensors k m) s).hom ≫
            moduleExteriorMap U.toScheme s π ≫ a.hom :=
  d.determinant_extension n hc k m hs hx

#check @jet_extension
#print axioms jet_extension
#print axioms Wedge.epi
#print axioms Wedge.powers
#print axioms Wedge.negative
#print axioms Wedge.quotient
#print axioms Wedge.quotient_epi
#print axioms Wedge.extends_map
#print axioms Cone.Data.regularProjection
#print axioms Cone.Data.determinant_extension

end
end RationalCurves
