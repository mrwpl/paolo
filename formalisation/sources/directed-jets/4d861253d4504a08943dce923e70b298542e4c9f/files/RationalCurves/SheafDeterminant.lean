import RationalCurves.GlueComparisons
import RationalCurves.WeightedSheafExterior
import RationalCurves.TensorSheafFrames

/-! Version 13, weighted monomials and determinants. The determinant
is an isomorphism of sheaves on the original scheme. Its right side is
a tensor power of the sheaf dual of the exterior power of the input. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {M L N : X.Modules} {A B U V : X.Opens}
  {r k : ℕ}

def LineChart.comparison (l : LineChart L U) (n : LineChart N U) (a : A ≤ U) :
    Γ(L,A) ≃ₗ[Γ(X,A)] Γ(N,A) :=
  (l.coord _ a).trans (n.coord _ a).symm

theorem LineChart.comparison_res (l : LineChart L U) (n : LineChart N U)
    (a : A ≤ U) (h : B ≤ A) (s : Γ(L,A)) :
    l.comparison n (h.trans a) (L.res h s) = N.res h (l.comparison n a s) := by
  apply (n.coord _ (h.trans a)).injective
  simp only [comparison, n.compat a h, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, l.compat a h]

def BundleFrame.negative (b : BundleFrame M U (Fin r)) (p : ℕ) :
    LineChart (moduleNegativePower (moduleExteriorPower X M r) p) U :=
  b.detChart.dual.power p

theorem BundleFrame.negative_change (b : BundleFrame M U (Fin r)) (c : BundleFrame M V (Fin r))
    (a : A ≤ U) (d : A ≤ V) (p : ℕ)
    (s : Γ(moduleNegativePower (moduleExteriorPower X M r) p,A)) :
    (c.negative p).coord _ d s = ((b.basis _ a).toMatrix (c.basis _ d)).det ^ p *
      (b.negative p).coord _ a s :=
  b.detChart.dual.power_change c.detChart.dual a d _
    (b.detChart.dual_change a c.detChart d _ (c.det_change b d a)) p s

namespace Weights
variable [NeZero k] [NeZero r] (W : Weights k) (m : ℕ)

def localComparison (b : BundleFrame M U (Fin r)) (a : A ≤ U) :
    Γ(moduleExteriorPower X (W.weightedSheaf M r m) (W.count r m),A) ≃ₗ[Γ(X,A)]
      Γ(moduleNegativePower (moduleExteriorPower X M r) (W.exponent r m),A) :=
  (W.weightedFrame m b).detChart.comparison (b.negative (W.exponent r m)) a

theorem localComparison_independent
    (b : BundleFrame M U (Fin r)) (c : BundleFrame M V (Fin r)) (a : A ≤ U) (d : A ≤ V) :
    W.localComparison m b a = W.localComparison m c d :=
  same_line_transition ((W.weightedFrame m b).detChart.coord _ a)
    ((W.weightedFrame m c).detChart.coord _ d) ((b.negative (W.exponent r m)).coord _ a)
    ((c.negative (W.exponent r m)).coord _ d) _
    (W.weighted_det_change m b c a d) (b.negative_change c a d _)

def determinantComparison (hr : BundleRank M r) :
    BasisComparison (moduleExteriorPower X (W.weightedSheaf M r m) (W.count r m))
      (moduleNegativePower (moduleExteriorPower X M r) (W.exponent r m)) where
  good A := RankOn M A r
  down a h := a.mono h
  cover := hr
  linear A a := W.localComparison m (Classical.choice a) (le_refl A)
  comm a h s := by
    rw [W.localComparison_independent m _ (Classical.choice a) _ h]
    exact LineChart.comparison_res _ _ le_rfl h s

/-- The determinant formula as a global isomorphism. -/
def sheafDeterminant (hr : BundleRank M r) :
    moduleExteriorPower X (W.weightedSheaf M r m) (W.count r m) ≅
      moduleNegativePower (moduleExteriorPower X M r) (W.exponent r m) :=
  (W.determinantComparison m hr).iso

theorem sheafDeterminant_on (hr : BundleRank M r) (b : BundleFrame M U (Fin r)) (a : A ≤ U)
    (s : Γ(moduleExteriorPower X (W.weightedSheaf M r m) (W.count r m),A)) :
    (W.sheafDeterminant m hr).hom.app A s = W.localComparison m b a s := by
  let d : RankOn M A r := ⟨b.restrict a⟩
  exact ((W.determinantComparison m hr).iso_on d s).trans
    (DFunLike.congr_fun (W.localComparison_independent m (Classical.choice d) b le_rfl a) s)

end Weights
end
end RationalCurves
