import RationalCurves.ExtendDeterminant
import RationalCurves.JetPresentation

/-! The determinant of the actual directed quotient on the regular
locus extends to the indicated negative power on the smooth variety. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] [IsIntegral X] {V : X.Modules}
  {i : V ⟶ Tangent.fields (overField K X)} [V.IsCoherent] [Mono i] (d : Data i)
  (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
  (hc : CharZero K ∨ IsIso i) (k : ℕ) [NeZero k] (m : ℕ)
  (hs : (cokernel i).IsTorsionFree) {x : X} (hx : x ∈ Pfaffian.regular i)

abbrev regularProjection :=
  d.projection n hc (rankAtStalk V x) k (Pfaffian.regular i).ι
    (fun y => regular_data hx y.property) m

include hs in
theorem determinant_extension :
    let U := Pfaffian.regular i
    let r := rankAtStalk V x
    let s := (Weights.jet k).count (r+1) m
    let L := moduleNegativePower (Reflexive.det V r) ((Weights.jet k).exponent (r+1) m)
    ∃ a : moduleExteriorPower U.toScheme (d.regular_directed n hc k m hx) s ≅
        (Scheme.Modules.pullback U.ι).obj L,
      ∃! φ : moduleExteriorPower X (d.tensors k m) s ⟶ L,
        (Scheme.Modules.pullback U.ι).map φ =
          Wedge.quotient U.ι (d.regularProjection n hc k m hx) s a := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (overField K X)
  have := isRegular_of_smoothOver (k := K) X
    (show Smooth (overField K X) from inferInstance)
  have := Omega_isFiniteType (overField K X)
  have := isLocallyFree_omega_of_smooth (overField K X)
  have := Reflexive.isLine i hs hx
  refine ⟨d.regular_det n hc k m hx ≪≫
    (Wedge.negative (Pfaffian.regular i).ι (Reflexive.onRegular i hs hx) _).symm, ?_⟩
  exact Wedge.extends_map _ _ (Pfaffian.big i hs hx) _ _

end
end RationalCurves.Cone.Data
