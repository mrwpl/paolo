import RationalCurves.SeedChartGrading
import RationalCurves.JetWeightQuotient

/-! Polynomial charts in families for the homogeneous quotient of the
actual directed-jet congruences. -/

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


open Jets

theorem Data.graded_cover (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) {x : X} (hx : x ∈ Pfaffian.splitOpen i r) :
    ∃ P : d.Chart n r, x ∈ P.c.base ∧ P.c.base ≤ Pfaffian.splitOpen i r ∧
      ∀ k : ℕ, ∃ f : Γ(punctured d.equations,P.c.domain) →+*
          Trunc (Parameters k (Fin (r+1)) Γ(X,P.c.base)) (k+1),
        P.c.Universal f ∧ P.family.IsChart (f ∘ P.w) ∧
        Jets.Graded wt wt (tupleMap (f ∘ P.w)).toRingHom := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  have := relative_smooth d.equations n
  have := SmoothOfRelativeDimension.smooth (n+1) (π₁ d.equations)
  obtain ⟨P,hx'⟩ := d.cover n hx
  refine ⟨P,hx',P.regular,fun k => ?_⟩
  obtain ⟨f,hf⟩ := P.universal_exists hc hx' k
  exact ⟨f,hf,P.is_chart hf,P.graded hf⟩

namespace Data.Chart
variable {d} (P : d.Chart n r)
variable {k : ℕ} {f : Γ(punctured d.equations,P.c.domain) →+*
    Trunc (Parameters k (Fin (r+1)) Γ(X,P.c.base)) (k+1)}
variable [NeZero k] (hf : P.c.Universal f) (m : ℕ)

def freeBasis (hf : P.c.Universal f) :
    Module.Basis ((Weights.jet k).Mon (r+1) m) Γ(X,P.c.base) (P.family.functions k m) :=
  (P.is_chart hf).pieceBasis m (P.graded hf)

theorem freeBasis_eval (hf : P.c.Universal f) (a : (Weights.jet k).Mon (r+1) m) :
    ((P.is_chart hf).pieceEquiv (P.graded hf) m (P.freeBasis m hf a)).val =
      MvPolynomial.monomial ((Weights.jet k).multi a) (1 : Γ(X,P.c.base)) := by
  rw [freeBasis,Family.IsChart.pieceBasis,Module.Basis.map_apply]
  exact (congrArg Subtype.val (((P.is_chart hf).pieceEquiv (P.graded hf) m).apply_symm_apply
    ((Weights.jet k).monomialBasis Γ(X,P.c.base) (r+1) m a))).trans
      ((Weights.jet k).basis_monomial Γ(X,P.c.base) a)

end Data.Chart
end Cone
end
end RationalCurves
