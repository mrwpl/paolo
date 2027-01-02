import RationalCurves.JetAlgebra.GlobalConeCoefficients
import RationalCurves.JetAlgebra.CurveDegrees
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.CurveAsSmoothProjectiveVariety
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.NefPullback
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.AmpleImpliesNef
import MiyaokaMori.AlgebraicGeometry.Chow.IntersectionNumber.DegreeZeroIffConstant

/-! Positivity of the manuscript's actual A=f*O_X(1). This reuses the
pinned ample/nef degree criterion for a nonconstant morphism and compares
the actual identity curve's degree with the curve's line-bundle degree. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

def identityIntegralCurve : IntegralCurve K C.toScheme where
  carrier := C.toScheme
  ι := 𝟙 C.toScheme
  isProper := by simpa only [Category.id_comp] using C.isProper
  dim_eq_one := C.dim_one

theorem identityIntegralCurve_degree (L : LineBundle C.toVariety) :
    (identityIntegralCurve C).degree L.toModules = L.degree := by
  letI : L.toModules.IsLineBundle := LineBundle.toModules_isLineBundle L
  letI : ((Scheme.Modules.pullback (𝟙 C.toScheme)).obj L.toModules).IsLineBundle :=
    Scheme.Modules.IsLineBundle.pullback (𝟙 C.toScheme) L.toModules
  rw [IntegralCurve.degree_eq_topSelfIntersection,LineBundle.degree_eq_topSelfIntersection C C.isProper L]
  calc
    _ = topSelfIntersection C.toScheme C.isProper
        ((Scheme.Modules.pullback (𝟙 C.toScheme)).obj L.toModules) :=
      topSelfIntersection_congr_over (IntegralCurve.over (identityIntegralCurve C)) inferInstance
        (by exact Category.id_comp _) _ _ _
    _ = _ := topSelfIntersection_congr C.toScheme C.isProper
      ((Scheme.Modules.pullback (𝟙 C.toScheme)).obj L.toModules) L.toModules
      ((pullbackId C.toScheme).app L.toModules)

theorem pullback_line_degree_positive [IsAlgClosed K] (X : SmoothProjectiveVariety K)
    (f : C.toScheme ⟶ X.toScheme) [f.IsOver (Spec (CommRingCat.of K))]
    (L : LineBundle X.toVariety) (hL : IsAmple L.toModules)
    (hnc : ∃ c c' : C.toScheme, f c ≠ f c') : 0 < (f ^* L).degree := by
  have : IsProper (X.toScheme ↘ Spec (CommRingCat.of K)) := IsProjectiveOver.isProper X.projective
  have : IsProper (f ≫ X.toScheme ↘ Spec (CommRingCat.of K)) := by
    rw [(inferInstance : f.IsOver (Spec (CommRingCat.of K))).1]
    exact C.isProper
  letI : IsProper f := IsProper.of_comp f (X.toScheme ↘ Spec (CommRingCat.of K))
  let Γ := identityIntegralCurve C
  let z := IntegralCurve.fundamentalClass (X := C.toVariety) Γ
  let D : ℤ := LineBundle.inter (X := C.toSmoothProjectiveVariety) (f ^* L) z
  have hnef : IsNef (X := C.toSmoothProjectiveVariety) (f ^* L) :=
    @IsNef.pullback K _ _ C.toSmoothProjectiveVariety X f
      ⟨(inferInstance : f.IsOver (Spec (CommRingCat.of K))).1⟩ inferInstance L
      (IsAmple.isNef (X := X) hL)
  have hn : ¬ IsConstantMorphism (Γ.ι ≫ f) := by
    rintro ⟨x,hx⟩
    obtain ⟨c,c',hne⟩ := hnc
    apply hne
    have hc : f c = x := by simpa [Γ,identityIntegralCurve] using hx c
    have hc' : f c' = x := by simpa [Γ,identityIntegralCurve] using hx c'
    exact hc.trans hc'.symm
  have hz : D ≠ 0 := fun h =>
    hn ((@degree_eq_zero_iff_constant K _ _ C.toSmoothProjectiveVariety X f
      ⟨(inferInstance : f.IsOver (Spec (CommRingCat.of K))).1⟩ inferInstance L hL Γ).mp h)
  have hp : 0 < D := by
    have hnneg : 0 ≤ D := hnef Γ
    omega
  have he : D = (f ^* L).degree :=
    (LineBundle.inter_fundamentalClass_eq_degree (X := C.toSmoothProjectiveVariety) (f ^* L) Γ).trans
      (identityIntegralCurve_degree C (f ^* L))
  rwa [he] at hp

theorem fullCurveLine_degree_positive [IsAlgClosed K] (X : SmoothProjectiveVariety K)
    (f : C.toScheme ⟶ X.toScheme) [f.IsOver (Spec (CommRingCat.of K))]
    (hnc : ∃ c c' : C.toScheme, f c ≠ f c') :
    0 < (LineBundle.ofModules (fullCurveLine X C f)).degree := by
  let L : LineBundle X.toVariety := LineBundle.ofModules (fullConeLine X)
  have hd := pullback_line_degree_positive C X f L (Cone.M_ample (fullJetData X).e) hnc
  have he : (LineBundle.ofModules (fullCurveLine X C f)).degree = (f ^* L).degree :=
    LineBundle.degree_congr (Iso.refl _)
  rw [he]
  exact hd

end
end RationalCurves.JetAlgebra
