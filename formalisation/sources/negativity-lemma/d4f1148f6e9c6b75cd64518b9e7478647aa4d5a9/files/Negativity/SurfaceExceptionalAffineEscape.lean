import Negativity.SurfaceExceptionalProperAffineConstant
import Negativity.SurfaceExceptionalCurveExistence

/-! A positive-dimensional proper integral curve embedded in a scheme
cannot be contained in one affine open. This is the geometric reason an
ample-section affine nonvanishing chart must miss part of an exceptional
surface curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set

namespace Negativity

universe u

theorem proper_integral_curve_closedImmersion_escapes_affine
    {k : Type u} [Field k]
    {C Y : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : krullDim C = 1)
    (i : C ⟶ Y) [IsClosedImmersion i]
    (W : Y.Opens) (hW : IsAffineOpen W) :
    ¬ ∀ c : C, i.base c ∈ W := by
  intro hinside
  have hrange : Set.range i.base ⊆ Set.range W.ι.base := by
    rintro z ⟨c, rfl⟩
    exact ⟨⟨i.base c, hinside c⟩, rfl⟩
  let j : C ⟶ W.toScheme := IsOpenImmersion.lift W.ι i hrange
  letI : IsAffine W.toScheme := hW
  have hfac : j ≫ W.ι = i := IsOpenImmersion.lift_fac W.ι i hrange
  have hpositive : (1 : WithBot ℕ∞) ≤ krullDim C := by
    rw [hC]
  obtain ⟨c, d, hcd⟩ := one_le_krullDim_iff.mp hpositive
  have hsame : i.base c = i.base d := by
    have hj := proper_integral_to_affine_constant sC j c d
    have hc := congrArg (fun g : C ⟶ Y => g.base c) hfac
    have hd := congrArg (fun g : C ⟶ Y => g.base d) hfac
    calc
      i.base c = W.ι.base (j.base c) := hc.symm
      _ = W.ι.base (j.base d) := by rw [hj]
      _ = i.base d := hd
  exact hcd.ne (i.isClosedEmbedding.injective hsame)

end Negativity
