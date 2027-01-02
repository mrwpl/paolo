import RationalCurves.JetWeightFrame
import RationalCurves.SheafDeterminant

/-! Identify the determinant line using a comparison in each chart.
The coefficient is computed in the direction opposite to the
transition of sections of the original bundle. -/

open AlgebraicGeometry CategoryTheory Opposite Module
open scoped Classical
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2400

variable {X : Scheme.{u}} {A B C : X.Opens} {J : Type v} {k r : ℕ} [NeZero k]

open AlgebraicGeometry.Scheme.Modules
variable [NeZero r]
namespace WeightCocycle
variable {W : Weights k} {m : ℕ} {U : Charts X J} (D : WeightCocycle U W r m)

variable {M : X.Modules} (f : ∀ i, BundleFrame M (U.domain i) (Fin r))
    (p : ℕ)

def localLine (i : J) (a : A ≤ U.domain i) :
    Γ(moduleExteriorPower X D.sheaf (W.count r m),A) ≃ₗ[Γ(X,A)]
    Γ(moduleNegativePower (moduleExteriorPower X M r) p,A) :=
  (D.frame i).detChart.comparison ((f i).negative p) a

def Matching : Prop :=
  ∀ i j A (a : A ≤ U.domain i) (b : A ≤ U.domain j),
    LinearMap.det (D.act i j a b) = (((f j).basis A b).toMatrix ((f i).basis A a)).det ^ p

variable (h : D.Matching f p)

include h in
theorem localLine_eq (i j : J) (a : A ≤ U.domain i) (b : A ≤ U.domain j) :
    D.localLine f p j b = D.localLine f p i a :=
  Weights.same_line_transition ((D.frame j).detChart.coord A b) ((D.frame i).detChart.coord A a)
    (((f j).negative p).coord A b) (((f i).negative p).coord A a)
    _ (D.det_change i j a b) (by rw [h i j A a b]; exact (f j).negative_change (f i) b a _)

def comparison (h : D.Matching f p) :
    BasisComparison (moduleExteriorPower X D.sheaf (W.count r m))
      (moduleNegativePower (moduleExteriorPower X M r) p) where
  good := Good U
  down u g := u.down g
  cover x := by
    obtain ⟨i,a⟩ := U.covers x
    exact ⟨_,a,i,le_rfl⟩
  linear A u := D.localLine f p u.choose u.choose_spec
  comm u e s := by
    rw [D.localLine_eq f p h u.choose _ (e.trans u.choose_spec)]
    exact LineChart.comparison_res _ _ _ e s

def determinant (h : D.Matching f p) :
    moduleExteriorPower X D.sheaf (W.count r m) ≅
      moduleNegativePower (moduleExteriorPower X M r) p :=
  (D.comparison f p h).iso

end WeightCocycle
end
end RationalCurves
