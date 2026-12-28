import RationalCurves.LinearDifferential
import RationalCurves.HigherTerms
import RationalCurves.WeightedChartAlgebra

/-! On the actual charts the order-q Taylor coordinate of any regular
function has a linear part given by the relative differential on the
lifted distribution, evaluated along the seed. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

namespace Data.Chart
variable {d} (P : d.Chart n r)

open Jets
variable {k : ℕ} {f : Γ(punctured d.equations,P.c.domain) →+*
    Trunc (Parameters k (Fin (r+1)) Γ(X,P.c.base)) (k+1)}

def jacobian (j : Fin (d.N+1)) (a : Fin (r+1)) :=
  P.c.slope a (P.w j)

theorem allowed [SmoothOfRelativeDimension n (overField K X)] (hc : CharZero K ∨ IsIso i)
    {x : X} (hx : x ∈ P.c.base) (k : ℕ) :
    IsEmpty P.c.Transverse ∨ ∀ j < k, IsUnit (j+1 : Γ(X,P.c.base)) := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  rcases hc with hz|hi
  · exact .inr (fun j _ => units_of_characteristic_zero (K := K) P.c.base j)
  · exact .inl (P.c.transverse_empty (by rw [same_rank i (n := n) (P.regular hx)]))

theorem taylor_linear [SmoothOfRelativeDimension n (overField K X)] (hc : CharZero K ∨ IsIso i)
    {x : X} (hx : x ∈ P.c.base) (hf : P.c.Universal f)
    (q : Fin k) (j : Fin (d.N+1)) (a : Fin (r+1)) :
    linearAt (q,a) (Jets.block (f ∘ P.w) (q,j)) = P.jacobian j a :=
  P.c.variation (seed_left d.equations) hf q a (P.allowed hc hx k) (P.w j)

theorem expansion [SmoothOfRelativeDimension n (overField K X)] (hc : CharZero K ∨ IsIso i)
    {x : X} (hx : x ∈ P.c.base) (hf : P.c.Universal f)
    (q : Fin k) (v : Γ(punctured d.equations,P.c.domain)) :
    ∃ Φ : Parameters k (Fin (r+1)) Γ(X,P.c.base),
      term (f v) q.succ = firstForm q (fun a => P.c.slope a v) + Φ ∧
      MvPolynomial.IsWeightedHomogeneous wt Φ (q.val+1) ∧ Ordinary.AtLeast 2 Φ := by
  have h : MvPolynomial.IsWeightedHomogeneous wt (term (f v) q.succ) (q.val+1) :=
    P.c.coefficient_weight (seed_left d.equations) hf v q.succ
  refine ⟨term (f v) q.succ - firstForm q (fun a => P.c.slope a v),
    by ring, h.sub (first_weight q (fun a => P.c.slope a v)),?_⟩
  exact remainder_order q _ h (fun a =>
    P.c.variation (seed_left d.equations) hf q a (P.allowed hc hx k) v)

end Data.Chart
end Cone
end
end RationalCurves
