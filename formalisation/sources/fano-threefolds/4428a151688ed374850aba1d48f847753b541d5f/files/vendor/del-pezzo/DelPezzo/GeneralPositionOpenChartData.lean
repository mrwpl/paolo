import DelPezzo.GeneralPositionOpenProposal
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.CoefficientAlgebra
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace DelPezzo.PlaneConfiguration
noncomputable section
variable (k : Type u) [Field k]

abbrev pivotOpen (i : Fin 3) : (plane k).left.Opens :=
  Proj.basicOpen (polyGrading k 2) (X i)

theorem pivotAffine (i : Fin 3) : IsAffineOpen (pivotOpen k i) :=
  Proj.isAffineOpen_basicOpen _ _ (Stacks.ProjectiveChart.X_mem_degree_one k i) Nat.one_pos

/-- Pull polynomial coordinates back along a field or scheme family lying in a chart. -/
def chartPull {W : Scheme.{u}} (g : W ⟶ (plane k).left) (i : Fin 3)
    (h : ⊤ ≤ g ⁻¹ᵁ pivotOpen k i) : MvPolynomial (Fin 2) k →+* Γ(W, ⊤) :=
  (g.appLE (pivotOpen k i) ⊤ h).hom.comp (Stacks.ProjectiveChart.sectionsChartEquiv k i).toRingHom

theorem point_range_le (q : Point k) (i : Fin 3) (h : value k q ∈ pivotOpen k i) :
    ⊤ ≤ q.left ⁻¹ᵁ pivotOpen k i := by
  intro z _
  change q.left z ∈ pivotOpen k i
  rw [@Subsingleton.elim (PrimeSpectrum k) _ z (IsLocalRing.closedPoint k)]
  exact h

def chartEval (q : Point k) (i : Fin 3) (h : value k q ∈ pivotOpen k i) :
    MvPolynomial (Fin 2) k →+* k :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom.comp (chartPull k q.left i (point_range_le k q i h))

def chartCoords (q : Point k) (i : Fin 3) (h : value k q ∈ pivotOpen k i) (j : Fin 2) : k :=
  chartEval k q i h (X j)

end
end DelPezzo.PlaneConfiguration
