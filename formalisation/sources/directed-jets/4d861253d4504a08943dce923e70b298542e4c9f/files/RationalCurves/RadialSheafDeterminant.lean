import RationalCurves.LiftedSheafFrames
import RationalCurves.SheafDeterminant

/-! The determinant identifications on the whole regular locus.
For two sets of lifts the relative change matrix has first column e₀
and lower right block equal to the change matrix for V. The top exterior
and weighted exterior identifications therefore glue across the cover. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Radial.Sequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Scheme.{u}} {E V : X.Modules} {A U U' : X.Opens} {d k : ℕ}
  {S : Sequence E V}

def Chart.compare (c : S.Chart U d) (a : A ≤ U) :
    Γ(moduleExteriorPower X E (d+1),A) ≃ₗ[Γ(X,A)] Γ(moduleExteriorPower X V d,A) :=
  c.total.detChart.comparison c.frame.detChart a

theorem Chart.compare_independent (c : S.Chart U d) (c' : S.Chart U' d)
    (a : A ≤ U) (b : A ≤ U') : c.compare a = c'.compare b :=
  Weights.same_line_transition (c.total.detChart.coord _ a) (c'.total.detChart.coord _ b)
    (c.frame.detChart.coord _ a) (c'.frame.detChart.coord _ b) _
    (c.total.det_change c'.total a b)
    (by rw [c'.total_det c b a]; exact c.frame.det_change c'.frame a b)

def detLine (S : Sequence E V) (h : BundleRank V d) :
    BasisComparison (moduleExteriorPower X E (d+1)) (moduleExteriorPower X V d) where
  good A := Nonempty (S.Chart A d)
  down h a := h.map fun c => c.restrict a
  cover := S.cover h
  linear _ a := (Classical.choice a).compare le_rfl
  comm a h s := by
    rw [Chart.compare_independent _ (Classical.choice a) _ h]
    exact LineChart.comparison_res _ _ le_rfl h s

def det (S : Sequence E V) (h : BundleRank V d) :
    moduleExteriorPower X E (d+1) ≅ moduleExteriorPower X V d := (S.detLine h).iso

theorem det_on (S : Sequence E V) (h : BundleRank V d) (c : S.Chart U d) (a : A ≤ U)
    (v : Γ(moduleExteriorPower X E (d+1),A)) :
    (S.det h).hom.app A v = c.compare a v := by
  let g : Nonempty (S.Chart A d) := ⟨c.restrict a⟩
  exact ((S.detLine h).iso_on g v).trans
    (DFunLike.congr_fun (Chart.compare_independent (Classical.choice g) c le_rfl a) v)

def Chart.comparePower (c : S.Chart U d) (a : A ≤ U) (n : ℕ) :
    Γ(moduleNegativePower (moduleExteriorPower X E (d+1)) n,A) ≃ₗ[Γ(X,A)]
      Γ(moduleNegativePower (moduleExteriorPower X V d) n,A) :=
  (c.total.negative n).comparison (c.frame.negative n) a

theorem Chart.comparePower_independent (c : S.Chart U d) (c' : S.Chart U' d)
    (a : A ≤ U) (b : A ≤ U') (n : ℕ) : c.comparePower a n = c'.comparePower b n :=
  Weights.same_line_transition ((c.total.negative n).coord _ a) ((c'.total.negative n).coord _ b)
    ((c.frame.negative n).coord _ a) ((c'.frame.negative n).coord _ b) _
    (c.total.negative_change c'.total a b n)
    (by rw [c.total_det c' a b]; exact c.frame.negative_change c'.frame a b n)

def detPower (S : Sequence E V) (h : BundleRank V d) (n : ℕ) :
    BasisComparison (moduleNegativePower (moduleExteriorPower X E (d+1)) n)
      (moduleNegativePower (moduleExteriorPower X V d) n) where
  good A := Nonempty (S.Chart A d)
  down h a := h.map fun c => c.restrict a
  cover := S.cover h
  linear _ a := (Classical.choice a).comparePower le_rfl n
  comm a h s := by
    rw [Chart.comparePower_independent _ (Classical.choice a) _ h n]
    exact LineChart.comparison_res _ _ le_rfl h s

def weighted [NeZero k] (S : Sequence E V) (h : BundleRank V d) (W : Weights k) (m : ℕ) :
    moduleExteriorPower X (W.weightedSheaf E (d+1) m) (W.count (d+1) m) ≅
      moduleNegativePower (moduleExteriorPower X V d) (W.exponent (d+1) m) :=
  W.sheafDeterminant m (S.rank h) ≪≫ (S.detPower h (W.exponent (d+1) m)).iso

end
end RationalCurves.Radial.Sequence
