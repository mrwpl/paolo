import RationalCurves.PolynomialOnImage
import RationalCurves.ScalarHorizontal

/-! From the scalar determinant computation to polynomial curves.
The two numerical inequalities are used on the very same curve. -/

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

open CurveDegree

include hc hs hclosed hx hD hd in
theorem polynomial_from_scalars (hX : IsProjectiveOver K X)
    (hf : f ≫ overField K X = overField K C.carrier)
    (hn : ∃ a b, f a ≠ f b) :
    ∃ (b : ℕ) (A : d.Chart n (rankAtStalk V (f c))) (W : X.Opens),
      (∃ a, f a ∈ W) ∧
      ∀ x ∈ W, x ∈ Set.range f → IsClosed ({x} : Set X) → A.Through b x := by
  letI : IsIntegral C.carrier := C.isIntegral
  have : IsProper (overField K X) := IsProjectiveOver.isProper hX
  have : IsProper (overField K C.carrier) := IsProjectiveOver.isProper C.projective
  have : IsProper (f ≫ overField K X) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f (overField K X)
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
  exact ⟨b,P.param.patch,P.polynomial_open R hR j hn' b cut hb hk hf hn c hP⟩

end
end RationalCurves.Cone.Data
