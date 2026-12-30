import RationalCurves.PositiveAlongBase
import RationalCurves.UniformCurveTest

/-! The negative integral curve on the actual projective directed
closure, using the rational slope and nonampleness established by Serre. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4300
open CurveDegree

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [Smooth (overField K X)]
  {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i}
  (C : SmoothProjectiveCurve K) [IsIntegral C.carrier] {f : C.carrier ⟶ X}
  {n r k : ℕ} (P : d.Plot f n r k) [NeZero k]
  (c : C.carrier) (hc : IsClosed ({c} : Set C.carrier))

include hc in
theorem horizontal (a : ℤ) (b q z : ℕ) (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q)
    (ha' : Intersection.HasCurveModuleDegree (asCurve K C.carrier) (d.curveLine f) a)
    (t : ℚ) (ht : (a : ℚ) / b < t) (e : ((q*k.factorial : ℕ) : ℚ)*t = z)
    (hn : ¬ IsAmple (P.twistLine (Point.line C c) q z)) :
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
  obtain ⟨w,m,hm,hw,test⟩ := P.uniform_test _ (Point.line_ample C c hc) a b q z ha hb hq t ht e
  letI : P.total.Over (Spec (CommRingCat.of K)) :=
    ⟨P.π ≫ (C.carrier ↘ Spec (CommRingCat.of K))⟩
  have : IsProper (C.carrier ↘ Spec (CommRingCat.of K)) := IsProjectiveOver.isProper C.projective
  have hp : IsProjectiveOver K P.total := by
    apply (isProjectiveOver_iff_isProper_and_isAmple K P.total).mpr
    exact ⟨show IsProper (P.π ≫ (C.carrier ↘ Spec (CommRingCat.of K))) from inferInstance,
      P.largeTwist (Point.line C c) w,inferInstance,hw⟩
  obtain ⟨R,h₁,h₂,h₃,hd,j,hj,hf,h⟩ := Positivity.adverse_curve K hp _ _ hw m hm hn
  obtain ⟨hneg,hpos,hneg'⟩ := test R hd.le j h
  have hg : (j ≫ P.π) ≫ (C.carrier ↘ Spec (CommRingCat.of K)) = R.toBase :=
    (Category.assoc _ _ _).trans hf
  obtain ⟨h₄,h₅,h₆⟩ := finite_base R hd C _ hg c hpos
  exact ⟨R,h₁,h₂,h₃,hd,j,hj,hg,h₄,h₅,h₆,hpos,
    compare_base R hd C _ hg c hc hpos _ ha',hneg,hneg'⟩

end
end RationalCurves.Cone.Data.Plot
