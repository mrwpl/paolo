import RationalCurves.NegativeHorizontal
import RationalCurves.ScalarObstruction

/-! Choose the harmonic order, clear the denominators and apply
the scalar-character contradiction before cutting a horizontal curve. -/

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
theorem negative_from_scalars :
    letI : IsIntegral C.carrier := C.isIntegral
    let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩
    ∃ a : ℤ, HasCurveModuleDegree R (d.curveLine f) a ∧ 0 ≤ a ∧
    ∃ b k : ℕ, k = d.system.δ*b ∧ 0 < b ∧
    ∃ hk : 2 ≤ k, letI : NeZero k := ⟨by omega⟩; ∃ P : d.Plot f n (rankAtStalk V (f c)) k, c ∈ P.site.toOpens ∧
    ∃ R : AlgebraicGeometry.Proj.SchemeOver K, ∃ _h₁ : IsIntegral R.scheme,
    ∃ _h₂ : IsNoetherian R.scheme, ∃ _h₃ : IsProper R.toBase,
    ∃ hd : topologicalKrullDim R.scheme = 1,
    ∃ j : R.scheme ⟶ P.total, ∃ _ : IsClosedImmersion j,
    let g := j ≫ P.π
    g ≫ (C.carrier ↘ Spec (CommRingCat.of K)) = R.toBase ∧
    IsFinite g ∧ IsDominant g ∧ Surjective g ∧
    0 < along R hd.le g (Point.line C c) ∧
    along R hd.le g (d.curveLine f) = a * along R hd.le g (Point.line C c) ∧
    (b : ℤ) * along R hd.le j P.ampleOver + k.factorial*a*along R hd.le g (Point.line C c) < 0 ∧
    along R hd.le j P.ampleOver < 0 := by
  letI : IsIntegral C.carrier := C.isIntegral
  let p := C.carrier ↘ Spec (CommRingCat.of K)
  have : IsProper p := IsProjectiveOver.isProper C.projective
  have : Smooth p := C.smooth
  have : IsNoetherian C.carrier := properFieldScheme_isNoetherian p
  have hC : topologicalKrullDim C.carrier ≤ 1 := le_of_eq C.dim_one
  let R : AlgebraicGeometry.Proj.SchemeOver K := ⟨C.carrier,p⟩
  let a := deg R hC (d.curveLine f)
  have ha : HasCurveModuleDegree R (d.curveLine f) a := spec R hC _
  obtain ⟨b,k,hk,hb,h₂,_,t,_,hlo,hhi,q,z,hq,_,he⟩ := d.choose_jets f (c := c) p hC a D ha hd
  have : NeZero k := ⟨by omega⟩
  obtain ⟨P,hP⟩ := d.plots f n hc k (regular_data hx hx)
  have := Point.invertible C c hclosed
  have hn := P.not_ample_from_scalars hc hs hx h₂ p hC D hD t hhi q z hq he _
    (Point.degree C c hclosed) hclosed (Point.proper_point C c hclosed)
  have ha' := d.curveLine_nonnegative f p hC a ha
  exact ⟨a,ha,ha',b,k,hk,hb,h₂,P,hP,
    Plot.horizontal C P c hclosed a b q z ha' hb hq ha t hlo he hn⟩

end
end RationalCurves.Cone.Data
