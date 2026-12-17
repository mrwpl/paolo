import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjectiveCoordinates
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart
import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.ChartAlgebra

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.LinearSystemScheme (chartCoords coordMor)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {n : ℕ}

private theorem coordinate_base :
    projToSpecCoeff k n = Stacks.LinearSystemScheme.projToSpec k n := by
  rw [projToSpecCoeff, Stacks.FiniteMorphismProjective.projZeroRingHom'_comp_algebraMap] <;> rfl

/-- The homogeneous coordinate ratio on a composite is the actual pullback
of its dehomogenized polynomial on the specified chart of the middle scheme. -/
theorem chartCoordinate_appLE {Z T : Scheme.{u}} (i : Z ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (g : T ⟶ Z) (j : Fin (n+1)) (h : ⊤ ≤ g ⁻¹ᵁ subschemeChart i j) (c : Fin (n+1)) :
    chartCoords (g ≫ i) j (top_unique h) c =
      (g.appLE (subschemeChart i j) ⊤ h).hom (chartPresentation i j (dehomCoeff k j (MvPolynomial.X c))) := by
  let V := AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X j)
  let t := sectionsChartEquiv k j (dehomCoeff k j (MvPolynomial.X c))
  have baseCoord : ((g ≫ i).appLE V ⊤ h).hom t = chartCoords (g ≫ i) j (top_unique h) c := by
    dsimp only [t]
    rw [sectionsChartEquiv_dehomCoeff k j 1 (MvPolynomial.X c) (by simpa using X_mem_degree_one k c)]
    rfl
  have comp : (g ≫ i).appLE V ⊤ h = i.app V ≫ g.appLE (subschemeChart i j) ⊤ h :=
    Scheme.Hom.comp_appLE g i V ⊤ h
  exact baseCoord.symm.trans (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom comp) t)

/-- Equality of two families in polynomial projective space from
unit-proportional coordinates in their respective charts, over the same base map. -/
theorem projective_eq_of_chart_unit {T : Scheme.{u}} (p q : T ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (s : T ⟶ Spec (.of k)) (ps : p ≫ projToSpecCoeff k n = s) (qs : q ≫ projToSpecCoeff k n = s)
    (j l : Fin (n+1)) (pj : p ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X j) = ⊤)
    (ql : q ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X l) = ⊤)
    (u : Γ(T,⊤)ˣ)
    (scaled : chartCoords q l ql = fun c => (u : Γ(T,⊤)) * chartCoords p j pj c) : p = q := by
  let x := chartCoords p j pj
  let y := chartCoords q l ql
  have hx := Stacks.LinearSystemScheme.span_range_chartCoords p j pj
  have hy := Stacks.LinearSystemScheme.span_range_chartCoords q l ql
  have scalars : projToSpecCoeff k n = Stacks.LinearSystemScheme.projToSpec k n := coordinate_base
  have hp : p = coordMor s x hx := Stacks.LinearSystemScheme.eq_coordMor_chartCoords s p
    ((congrArg (p ≫ ·) scalars.symm).trans ps) j pj
  have hq : q = coordMor s y hy := Stacks.LinearSystemScheme.eq_coordMor_chartCoords s q
    ((congrArg (q ≫ ·) scalars.symm).trans qs) l ql
  have hscaled : Ideal.span (Set.range (fun c => (u : Γ(T,⊤)) * x c)) = ⊤ :=
    (congrArg (fun a : Fin (n+1) → Γ(T,⊤) => Ideal.span (Set.range a)) scaled.symm).trans hy
  have congrCoords (v w : Fin (n+1) → Γ(T,⊤)) (sv : Ideal.span (Set.range v) = ⊤)
      (sw : Ideal.span (Set.range w) = ⊤) (vw : v = w) : coordMor s v sv = coordMor s w sw := by
    subst w
    rfl
  exact hp.trans ((Stacks.LinearSystemScheme.coordMor_unit_mul s x hx u hscaled).symm.trans
    ((congrCoords _ _ hscaled hy scaled.symm).trans hq.symm))

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
