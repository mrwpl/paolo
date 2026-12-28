import RationalCurves.NonAmpleSlope

/-! Check with the exterior bidual, point divisor, twist and the two
pullbacks spelled out, without a rational line convention. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000
set_option maxRecDepth 4600

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [Smooth (Cone.overField K X)] [IsIntegral X]
  {V : X.Modules} {i : V ⟶ Tangent.fields (Cone.overField K X)}
  [V.IsCoherent] [Mono i] (d : Cone.Data i) (C : SmoothProjectiveCurve K)
  (f : C.carrier ⟶ X) (n : ℕ) [SmoothOfRelativeDimension n (Cone.overField K X)]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  (c : C.carrier) (hclosed : IsClosed ({c} : Set C.carrier)) (hx : f c ∈ Pfaffian.regular i)
  (D : ℤ)
  (hD : HasCurveModuleDegree (⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩ :
    AlgebraicGeometry.Proj.SchemeOver K)
    ((Scheme.Modules.pullback f).obj (moduleSheafDual (moduleSheafDual (moduleExteriorPower X V (rankAtStalk V (f c)))))) D)
  (hd : 0 < D)

include hc hs hclosed hx hD hd in
theorem nonample_expanded :
    letI : IsIntegral C.carrier := C.isIntegral
    let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩
    let r := rankAtStalk V (f c) + 1
    ∃ a : ℤ, HasCurveModuleDegree R ((Scheme.Modules.pullback f).obj (Cone.M d.e)) a ∧ 0 ≤ a ∧
    ∃ b k : ℕ, k = d.system.δ*b ∧ 0 < b ∧
    ∃ hk : 2 ≤ k, letI : NeZero k := ⟨by omega⟩; ∃ t : ℚ, 0 < t ∧ (a : ℚ) / b < t ∧
        t < (D : ℚ) * harmonic k / (r * (k : ℚ)) ∧
      ∃ q z : ℕ, 0 < q ∧ 0 < z ∧ ((q * k.factorial : ℕ) : ℚ) * t = z ∧
      ∃ P : d.Plot f n (rankAtStalk V (f c)) k, c ∈ P.site.toOpens ∧
        ¬ IsAmple (Scheme.Modules.tensor
          (tensorPow ((Scheme.Modules.pullback P.ι).obj
            (Ambient.twist ((Scheme.Modules.pullback f).obj (Cone.M d.e))
              k (d.N+1) k.factorial)) q)
          (tensorPow ((Scheme.Modules.pullback P.π).obj
            (CartierDivisor.lineBundle (Divisor.ofPoint (C := C) c)).toModules) z)) :=
  d.nonample_slope C f n hc hs c hclosed hx D hD hd

#check Cone.Data.Plot.progression
#check Cone.Data.Plot.not_ample
#check Cone.Data.nonample_slope
#check nonample_expanded
#print axioms nonample_expanded
#print axioms Fibre.powerRight
#print axioms Fibre.rationalLine
#print axioms Fibre.power_comp
#print axioms Fibre.powers
#print axioms Cone.Data.Plot.ampleOver
#print axioms Cone.Data.Plot.power_iso
#print axioms Cone.Data.Plot.twistLine
#print axioms Cone.Data.Plot.twistLine_isLine
#print axioms Cone.Data.Plot.progression
#print axioms Cone.Data.Plot.not_ample
#print axioms Cone.Data.nonample_slope
end
end RationalCurves
