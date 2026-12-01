import Negativity.SurfaceExceptionalCurveExistence
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! A proper integral scheme over a field has field-valued global
functions.  Hence every map from it into an affine scheme has a singleton
topological image.  This holds over arbitrary fields and for singular
source curves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem proper_integral_to_affine_constant
    {k : Type u} [Field k]
    {C W : Scheme.{u}} [IsIntegral C] [IsAffine W]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (i : C ⟶ W) (c d : C) :
    i.base c = i.base d := by
  letI : Field Γ(C, ⊤) :=
    (isField_of_universallyClosed k sC).toField
  have hspec : C.toSpecΓ.base c = C.toSpecΓ.base d := by
    change (C.toSpecΓ.base c : PrimeSpectrum Γ(C, ⊤)) =
      (C.toSpecΓ.base d : PrimeSpectrum Γ(C, ⊤))
    exact Subsingleton.elim (α := PrimeSpectrum Γ(C, ⊤)) _ _
  have hc := congrArg
    (fun g : C ⟶ Spec Γ(W, ⊤) => g.base c)
    (Scheme.toSpecΓ_naturality i)
  have hd := congrArg
    (fun g : C ⟶ Spec Γ(W, ⊤) => g.base d)
    (Scheme.toSpecΓ_naturality i)
  apply W.toSpecΓ.isEmbedding.injective
  calc
    W.toSpecΓ.base (i.base c) =
        (Spec.map i.appTop).base (C.toSpecΓ.base c) := hc
    _ = (Spec.map i.appTop).base (C.toSpecΓ.base d) := by rw [hspec]
    _ = W.toSpecΓ.base (i.base d) := hd.symm

end Negativity
