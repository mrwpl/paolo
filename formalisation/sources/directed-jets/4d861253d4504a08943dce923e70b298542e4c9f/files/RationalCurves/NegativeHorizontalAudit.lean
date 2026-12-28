import RationalCurves.NegativeHorizontal

/-! The negative curve uses only the exterior bidual hypothesis, a
regular closed base point and the prescribed characteristic branches. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

open CategoryTheory.Limits AlgebraicGeometry.Intersection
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

open CurveDegree

include hc hs hclosed hx hD hd in
theorem negative_horizontal_expanded :
    letI : IsIntegral C.carrier := C.isIntegral
    let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩
    ∃ a : ℤ, HasCurveModuleDegree R ((Scheme.Modules.pullback f).obj (Cone.M d.e)) a ∧ 0 ≤ a ∧
    ∃ b k : ℕ, k = d.system.δ*b ∧ 0 < b ∧
    ∃ hk : 2 ≤ k, letI : NeZero k := ⟨by omega⟩; ∃ P : d.Plot f n (rankAtStalk V (f c)) k, c ∈ P.site.toOpens ∧
    ∃ R : AlgebraicGeometry.Proj.SchemeOver K, ∃ _h₁ : IsIntegral R.scheme,
    ∃ _h₂ : IsNoetherian R.scheme, ∃ _h₃ : IsProper R.toBase,
    ∃ hd : topologicalKrullDim R.scheme = 1,
    ∃ j : R.scheme ⟶ P.total, ∃ _ : IsClosedImmersion j,
    let g := j ≫ (P.ι ≫ (d.projective f k).hom)
    g ≫ (C.carrier ↘ Spec (CommRingCat.of K)) = R.toBase ∧
    IsFinite g ∧ IsDominant g ∧ Surjective g ∧
    0 < deg R hd.le ((Scheme.Modules.pullback g).obj
      (CartierDivisor.lineBundle (Divisor.ofPoint (C := C) c)).toModules) ∧
    deg R hd.le ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj (Cone.M d.e))) = a * deg R hd.le ((Scheme.Modules.pullback g).obj
      (CartierDivisor.lineBundle (Divisor.ofPoint (C := C) c)).toModules) ∧
    (b : ℤ) * deg R hd.le ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback P.ι).obj
      (Ambient.twist ((Scheme.Modules.pullback f).obj (Cone.M d.e)) k (d.N+1) k.factorial))) + k.factorial*a*deg R hd.le ((Scheme.Modules.pullback g).obj
      (CartierDivisor.lineBundle (Divisor.ofPoint (C := C) c)).toModules) < 0 ∧
    deg R hd.le ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback P.ι).obj
      (Ambient.twist ((Scheme.Modules.pullback f).obj (Cone.M d.e)) k (d.N+1) k.factorial))) < 0 :=
  d.negative_curve C f n hc hs c hclosed hx D hD hd

#check negative_horizontal_expanded
#check CurveDegree.finite_base
#check Cone.Data.Plot.horizontal
#check Cone.Data.negative_curve
#print axioms CurveDegree.closed_off_generic
#print axioms CurveDegree.constant_zero
#print axioms CurveDegree.generic_of_degree
#print axioms CurveDegree.dominant_of_degree
#print axioms CurveDegree.finite_base
#print axioms CurveDegree.compare_base
#print axioms Cone.Data.Plot.horizontal
#print axioms Cone.Data.negative_curve
#print axioms negative_horizontal_expanded
end
end RationalCurves
