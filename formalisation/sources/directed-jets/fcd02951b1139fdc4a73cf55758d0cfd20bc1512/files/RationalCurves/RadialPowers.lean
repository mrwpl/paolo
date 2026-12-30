import RationalCurves.RadialGlue
import RationalCurves.FrameEvaluation

/-! Tensor coordinates of the seed give a generating family even
if its exponent is divisible by the residue characteristic. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u v
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace Radial
variable {Z : Scheme.{u}} {T L : Z.Modules} [T.IsLineBundle] [L.IsLineBundle]

open ProjectiveFactorEquationVanishes
variable {N : ℕ} (s : Fin (N+1) → Γ(L,⊤)) (p : ℕ)

theorem pure (i : Fin (N+1)) :
    monomialOn L ⊤ s p (fun _ => i) = framePow (s i) p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [monomialOn,ih,framePow_succ]

theorem spans_pow (hs : Spans s) :
    Spans (monomialOn L ⊤ s p) := by
  intro z
  obtain ⟨U,hz,i,hi⟩ := hs z
  refine ⟨U,hz,fun _ => i,?_⟩
  rw [pure,framePow_res]
  exact isFrame_framePow hi p

theorem tensor_factor (hs : Spans s)
    (e : (Fin p → Fin (N+1)) → Γ(moduleTensor T (tensorPow L p),⊤))
    (he : Aligned (monomialOn L ⊤ s p) e) :
    ∃ t : Γ(T,⊤), ∀ I, e I = moduleTensorSection t (monomialOn L ⊤ s p I) :=
  factor _ e (spans_pow s p hs) he

end Radial
end
end RationalCurves.Ambient
