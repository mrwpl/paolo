import RationalCurves.HighVariables
import RationalCurves.NegativeHorizontal

/-! The cutoff and negative factorial twist simultaneously on a
single actual horizontal integral curve of directed jets. -/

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
theorem truncated_curve :
    letI : IsIntegral C.carrier := C.isIntegral
    ∃ b k : ℕ, k = d.system.δ*b ∧ 0 < b ∧
    ∃ hk : 2 ≤ k, letI : NeZero k := ⟨by omega⟩; ∃ P : d.Plot f n (rankAtStalk V (f c)) k, c ∈ P.site.toOpens ∧
    ∃ R : AlgebraicGeometry.Proj.SchemeOver K, ∃ _h₁ : IsIntegral R.scheme,
    ∃ _h₂ : IsNoetherian R.scheme, ∃ _h₃ : IsProper R.toBase,
    ∃ hd : topologicalKrullDim R.scheme = 1,
    ∃ j : R.scheme ⟶ P.total, ∃ _ : IsClosedImmersion j,
    let g := j ≫ P.π
    g ≫ (C.carrier ↘ Spec (CommRingCat.of K)) = R.toBase ∧
    IsFinite g ∧ IsDominant g ∧ Surjective g ∧
    along R hd.le (j ≫ P.ι) (d.polarization f k) < 0 ∧
    Ambient.Block.Cut (j ≫ P.ι) b := by
  letI : IsIntegral C.carrier := C.isIntegral
  obtain ⟨a,_,_,b,k,hk,hb,h₂,P,hP,R,h₁,h₂',h₃,hR,j,hj,hg,h₄,h₅,h₆,_,he,hneg,hn⟩ :=
    d.negative_curve C f n hc hs c hclosed hx D hD hd
  letI : NeZero k := ⟨by omega⟩
  unfold Plot.ampleOver at hn hneg
  rw [along_comp] at hn hneg
  refine ⟨b,k,hk,hb,h₂,P,hP,R,h₁,h₂',h₃,hR,j,hj,hg,h₄,h₅,h₆,hn,?_⟩
  intro q hq I
  refine Ambient.Block.cutoff R hR.le (j ≫ P.ι) q b ?_ hn hq I
  change b * along R hR.le (j ≫ P.ι) (d.polarization f k) + (k.factorial : ℤ) *
    along R hR.le ((j ≫ P.ι) ≫ (d.projective f k).hom) (d.curveLine f) < 0
  rw [Category.assoc,← show P.π = P.ι ≫ (d.projective f k).hom from rfl,he,← mul_assoc]
  exact hneg

end
end RationalCurves.Cone.Data
