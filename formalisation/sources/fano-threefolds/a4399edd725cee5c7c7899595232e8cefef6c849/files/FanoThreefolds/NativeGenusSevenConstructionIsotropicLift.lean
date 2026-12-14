import FanoThreefolds.NativeGenusSevenConstructionGrassmannianMap
import FanoThreefolds.NativeGenusSevenConstructionAffineEvaluation
import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjectiveCoordinates

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

/-- A literal normalized split-isotropic quotient in any of the even transversal
charts lifts to the supplied Cartan scheme, with its original structure morphism. -/
theorem lift_even_graph {T : Scheme.{u}} (s : T ⟶ Spec (.of k)) (j : Fin 16)
    (a : Fin 10 → Γ(T,⊤)) :
    ∃ g : T ⟶ (spinorIdeal k).subscheme,
      g ≫ spinorToGrassmannian k = intoGrassmannianOver s (evenMask j) (graphChart _ a) ∧
      g ≫ (spinorIdeal k).subschemeι ≫ projToSpecCoeff k 15 = s ∧
      g ⁻¹ᵁ subschemeChart (spinorIdeal k).subschemeι j = ⊤ := by
  let i := (spinorIdeal k).subschemeι
  let U := subschemeChart i j
  let p := i ≫ projToSpecCoeff k 15
  let κ : k →+* Γ(T,⊤) := Stacks.LinearSystemScheme.structRingHom k s
  let ev : MvPolynomial (Fin 10) k →+* Γ(T,⊤) := eval₂Hom κ a
  let φ : Spinor.ChartRing k j →+* Γ(T,⊤) := ev.comp (Spinor.chartRingEquiv k j).toRingHom
  obtain ⟨g,h,eqn⟩ := affine_evaluation U (isAffineOpen_subschemeChart i j) (CommRingCat.ofHom φ)
  have base : g ≫ p = s := by
    apply ext_to_Spec
    have apps : (g ≫ p).appTop = p.appLE ⊤ U le_top ≫ g.appLE U ⊤ h :=
      ((g ≫ p).app_eq_appLE (U := ⊤)).trans
        (Scheme.Hom.appLE_comp_appLE g p ⊤ U ⊤ le_top h).symm
    change (Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ p).appTop = (Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop
    rw [apps, eqn]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change φ ((p.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) = κ c
    exact (congrArg φ (chartPresentation_C i j c).symm).trans
      ((congrArg ev (chartRingEquiv_scalar k j c)).trans (MvPolynomial.eval₂Hom_C κ a c))
  have coordinates : φ ∘ schemeCoordinates k j = chartVector j a := by
    have vars : ev ∘ (MvPolynomial.X (σ := Fin 10) (R := k)) = a :=
      funext (fun t => eval₂Hom_X' κ a t)
    funext t
    change ev (Spinor.chartRingEquiv k j (schemeCoordinates k j t)) = _
    rw [chartRingEquiv_coordinate]
    exact (congrFun (chartVector_map ev j (MvPolynomial.X (R := k))) t).trans
      (congrFun (congrArg (chartVector j) vars) t)
  have functions : (g.appLE U ⊤ h).hom = φ := congrArg CommRingCat.Hom.hom eqn
  have recover : (g.appLE U ⊤ h).hom ∘ parameters j (schemeCoordinates k j) = a :=
    (congrArg (fun f : Spinor.ChartRing k j →+* Γ(T,⊤) => f ∘ parameters j (schemeCoordinates k j))
      functions).trans ((parameters_map φ j (schemeCoordinates k j)).trans
        ((congrArg (parameters j) coordinates).trans (parameters_chartVector j a)))
  refine ⟨g,(spinorToGrassmannian_on_chart g j h).trans ?_,base,top_unique h⟩
  exact congrArg₂ (fun (t : T ⟶ Spec (.of k)) (v : Fin 10 → Γ(T,⊤)) =>
    intoGrassmannianOver t (evenMask j) (graphChart (evenMask j) v)) base recover

theorem lift_even_isotropic {T : Scheme.{u}} (s : T ⟶ Spec (.of k)) (j : Fin 16)
    (v : T ⟶ QuotientChart (evenMask j)) (iso : TotallyIsotropic (familyMatrix _ v)) :
    ∃ g : T ⟶ (spinorIdeal k).subscheme, g ≫ spinorToGrassmannian k = intoGrassmannianOver s (evenMask j) v ∧
      g ≫ (spinorIdeal k).subschemeι ≫ projToSpecCoeff k 15 = s ∧
      g ⁻¹ᵁ subschemeChart (spinorIdeal k).subschemeι j = ⊤ := by
  obtain ⟨a,eqn⟩ := (isotropicChartEquiv T (evenMask j)).surjective ⟨v,iso⟩
  have h : graphChart (evenMask j) a = v := congrArg Subtype.val eqn
  simpa only [←h] using lift_even_graph s j a

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
