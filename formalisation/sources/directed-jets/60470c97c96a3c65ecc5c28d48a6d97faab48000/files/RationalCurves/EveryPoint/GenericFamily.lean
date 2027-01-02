import RationalCurves.EveryPoint.Horizontal
import RationalCurves.ScalarHorizontal

/-! The single generic polynomial. Keep the two degree inequalities on
the same horizontal curve and pass to its generic point only once. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves.Cone.Data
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
    ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (f c)))) D)
  (hd : 0 < D)

open CurveDegree EveryPoint

include hc hs hclosed hx hD hd in

theorem generic_family :
    ∃ (b : ℕ) (A : d.Chart n (rankAtStalk V (f c))) (Y : Scheme.{u}),
      ∃ _hY : IsIntegral Y, topologicalKrullDim Y = 1 ∧
      ∃ g : Y ⟶ C.carrier, IsFinite g ∧ Surjective g ∧
      ∃ h : (g ≫ f) (genericPoint Y) ∈ A.c.base,
      ∃ (L : Type u) (_ : Field L) (ι : Y.functionField →+* L),
        ι.Finite ∧
        let α := ι.comp (atGeneric (g ≫ f) A.c.base h)
        ∃ Q, A.ExtendedSolution (α.comp (fieldOn K A.c.base)) α b Q := by
  letI : IsIntegral C.carrier := C.isIntegral
  obtain ⟨a,_,_,b,k,hk,hb,h₂,P,hP,R,h₁,h₂',h₃,hR,j,hj,hg,h₄,h₅,h₆,_,he,hneg,hn'⟩ :=
    d.negative_from_scalars C f n hc hs c hclosed hx D hD hd
  letI : NeZero k := ⟨by omega⟩
  unfold Plot.ampleOver at hn' hneg
  rw [along_comp] at hn' hneg
  have cut : Ambient.Block.Cut (j ≫ P.ι) b := by
    intro q hq I
    refine Ambient.Block.cutoff R hR.le (j ≫ P.ι) q b ?_ hn' hq I
    change b * along R hR.le (j ≫ P.ι) (d.polarization f k) + (k.factorial : ℤ) *
      along R hR.le ((j ≫ P.ι) ≫ (d.projective f k).hom) (d.curveLine f) < 0
    rw [Category.assoc,← show P.π = P.ι ≫ (d.projective f k).hom from rfl,he,← mul_assoc]
    exact hneg
  exact ⟨b,P.param.patch,R.scheme,h₁,hR,j ≫ P.π,h₄,h₆,
    Plot.Extension.generic_solution P R hR j hn' b cut hb hk c hP⟩

end
end RationalCurves.Cone.Data
