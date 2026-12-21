import FanoThreefolds.NativeGenusSevenConstructionIsotropicLift
import FanoThreefolds.NativeGenusSevenConstructionPureLine
import FanoThreefolds.NativeGenusSevenConstructionProjectiveFamilyCoordinates

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.LinearSystemScheme (chartCoords coordMor)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {T : Scheme.{u}}

private abbrev baseScheme := (spinorIdeal k).subscheme
private abbrev jSpin := (spinorIdeal k).subschemeι
private abbrev chartOpen (j : Fin 16) := subschemeChart (jSpin (k := k)) j
private abbrev graphCoeffs (g : T ⟶ baseScheme (k := k)) (j : Fin 16) (h : ⊤ ≤ g ⁻¹ᵁ chartOpen j) :=
  (g.appLE _ ⊤ h).hom ∘ parameters j (schemeCoordinates k j)

private theorem coordinates_graph (g : T ⟶ baseScheme (k := k)) (j : Fin 16)
    (h : ⊤ ≤ g ⁻¹ᵁ chartOpen j) :
    chartCoords (g ≫ jSpin) j (top_unique h) = chartVector j (graphCoeffs g j h) := by
  let ev := (g.appLE _ ⊤ h).hom
  have gr : chartVector j (graphCoeffs g j h) = ev ∘ schemeCoordinates k j :=
    (chartVector_map ev j (parameters j (schemeCoordinates k j))).symm.trans
      (congrArg (ev ∘ ·) (chartVector_recover j _ (schemeCoordinates_pivot k j)
        (schemeCoordinates_valid k j)))
  funext c
  exact (chartCoordinate_appLE jSpin g j h c).trans (congrFun gr c).symm

private theorem graph_projection (s : T ⟶ Spec (.of k)) (j : Fin 16) (a : Fin 10 → Γ(T,⊤)) :
    intoGrassmannianOver s (evenMask j) (graphChart (evenMask j) a) ≫
        Grassmannian.schemeOver.toIntegral 5 10 (Spec (.of k)) =
      graphChart (evenMask j) a ≫ Grassmannian.chart 5 10 (pivot (evenMask j)) :=
  pullback.lift_snd _ _ _

/-- Two half-spin families landing in possibly *different* spinor charts are
equal as morphisms whenever their actual Grassmannian images agree. -/
theorem family_ext_on_charts (g h : T ⟶ baseScheme (k := k)) (j l : Fin 16)
    (gj : ⊤ ≤ g ⁻¹ᵁ chartOpen j) (hl : ⊤ ≤ h ⁻¹ᵁ chartOpen l)
    (eqn : g ≫ spinorToGrassmannian k = h ≫ spinorToGrassmannian k) : g = h := by
  let a := graphCoeffs g j gj
  let b := graphCoeffs h l hl
  let p := g ≫ jSpin
  let q := h ≫ jSpin
  let s := p ≫ projToSpecCoeff k 15
  have base : q ≫ projToSpecCoeff k 15 = s := by
    have e := congrArg (· ≫ (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom) eqn.symm
    simpa only [p,q,s,Category.assoc,spinorToGrassmannian_over] using e
  have mats : graphChart (evenMask j) a ≫ Grassmannian.chart 5 10 (pivot (evenMask j)) =
      graphChart (evenMask l) b ≫ Grassmannian.chart 5 10 (pivot (evenMask l)) := by
    have overEq : intoGrassmannianOver (p ≫ projToSpecCoeff k 15) (evenMask j) (graphChart (evenMask j) a) =
        intoGrassmannianOver (q ≫ projToSpecCoeff k 15) (evenMask l) (graphChart (evenMask l) b) :=
      (spinorToGrassmannian_on_chart g j gj).symm.trans (eqn.trans (spinorToGrassmannian_on_chart h l hl))
    let forget := Grassmannian.schemeOver.toIntegral 5 10 (Spec (.of k))
    exact (graph_projection (p ≫ projToSpecCoeff k 15) j a).symm.trans
      ((congrArg (· ≫ forget) overEq).trans (graph_projection (q ≫ projToSpecCoeff k 15) l b))
  obtain ⟨E,_,e⟩ := Grassmannian.exists_isUnit_det_chartMatrix_eq_mul
    (k := 5) (n := 10) (ι := pivot (evenMask j)) (κ := pivot (evenMask l))
    (graphChart (evenMask j) a) (graphChart (evenMask l) b) mats
  change familyMatrix _ (graphChart _ a) = E * familyMatrix _ (graphChart _ b) at e
  rw [graphChart_matrix,graphChart_matrix] at e
  obtain ⟨u,hu⟩ := spinors_proportional_of_row_equivalence j l a b E e
  let x := chartCoords p j (top_unique gj)
  let y := chartCoords q l (top_unique hl)
  have hxy : y = fun c => (u : Γ(T,⊤)) * x c :=
    (coordinates_graph h l hl).trans (hu.trans
      (congrArg (fun t : Fin 16 → Γ(T,⊤) => fun c => (u : Γ(T,⊤)) * t c)
        (coordinates_graph g j gj).symm))
  apply (cancel_mono (jSpin (k := k))).mp
  exact projective_eq_of_chart_unit p q s rfl base j l (top_unique gj) (top_unique hl) u hxy

/-- The half-spin map is a monomorphism on arbitrary test schemes, including
nonreduced schemes and families admitting no single global affine frame. -/
theorem spinorToGrassmannian_mono (k : Type u) [Field k] : Mono (spinorToGrassmannian k) := by
  constructor
  intro T g h gh
  let V (b : Fin 16 × Fin 16) : T.Opens := (g ⁻¹ᵁ chartOpen b.1) ⊓ (h ⁻¹ᵁ chartOpen b.2)
  have cover : (⨆ b, V b) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have chart (y : baseScheme (k := k)) : ∃ j, y ∈ chartOpen j :=
      TopologicalSpace.Opens.mem_iSup.mp ((iSup_subschemeChart_eq_top (jSpin (k := k))).symm ▸
        (show y ∈ (⊤ : (baseScheme (k := k)).Opens) from trivial))
    obtain ⟨j,hj⟩ := chart (g x)
    obtain ⟨l,hl⟩ := chart (h x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(j,l),hj,hl⟩
  let C := T.openCoverOfIsOpenCover V cover
  apply C.hom_ext
  intro b
  apply family_ext_on_charts ((V b).ι ≫ g) ((V b).ι ≫ h) b.1 b.2
  · exact fun y _ => y.property.1
  · exact fun y _ => y.property.2
  · simpa only [Category.assoc] using congrArg ((V b).ι ≫ ·) gh

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
