import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.IntegralCurve
import MiyaokaMori.Paper.S1Intro.DegreeIdentity
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.VectorBundleDegree
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The exact mathematical target, not a proof of bend and break.

The rational curve is an actual integral closed image curve, and its
function-field isomorphism preserves the original complex constants.
The anticanonical identity is reused from MiyaokaMori, pinned at
19bb10861c147ef393d002cdb03489130b653880 (Apache-2.0).
No bend-and-break endpoint is imported or invoked here.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection

namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Constants in the function field come from the given complex structure. -/
def complexConstants (Y : Scheme) [Y.Over (Spec (CommRingCat.of ℂ))] [IsIntegral Y] :
    ℂ →+* Y.functionField :=
  haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y,trivial⟩⟩
  (Y.germToFunctionField ⊤).hom.comp
    (((Y ↘ Spec (CommRingCat.of ℂ)).appLE ⊤ ⊤ le_top).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)

/-- Incidence with a rational integral image curve, with no tangency condition. -/
def RationalThrough {X : Scheme} [X.Over (Spec (CommRingCat.of ℂ))] (x : X) : Prop :=
  ∃ Γ : IntegralCurve ℂ X,
    (∃ e : Γ.carrier.functionField ≃+* RatFunc ℂ,
      ∀ a : ℂ, e (complexConstants Γ.carrier a) = algebraMap ℂ (RatFunc ℂ) a) ∧
    ∃ y : Γ.carrier, Γ.ι y = x

/-- A single nonempty open of the actual image; the marked points are closed. -/
def GeneralRationalImage (X : SmoothProjectiveVariety ℂ) (C : SmoothProjectiveCurve ℂ)
    (f : C.toScheme ⟶ X.toScheme) : Prop :=
  IsIntegral f.image ∧ ∃ U : f.image.Opens, Nonempty U ∧
    ∀ x ∈ U, IsClosed ({x} : Set f.image) → RationalThrough (f.imageι x)

/-- The manuscript's statement. This definition is the pending target,
not a theorem or a hypothesis used to construct the proof. -/
def BendAndBreakStatement : Prop :=
  ∀ (X : SmoothProjectiveVariety ℂ) (C : SmoothProjectiveCurve ℂ)
    (f : C.toScheme ⟶ X.toScheme) [f.IsOver (Spec (CommRingCat.of ℂ))]
    (D : CartierDivisor X.toVariety),
    CartierDivisor.IsCanonical X D → (∃ c c', f c ≠ f c') →
    0 < intersectionNumber X (-D) (curveCycleClassPushforward f) →
    GeneralRationalImage X C f

theorem anticanonical_degree (X : SmoothProjectiveVariety ℂ)
    (C : SmoothProjectiveCurve ℂ) (f : C.toScheme ⟶ X.toScheme)
    [f.IsOver (Spec (CommRingCat.of ℂ))] (D : CartierDivisor X.toVariety)
    (hD : CartierDivisor.IsCanonical X D) :
    intersectionNumber X (-D) (curveCycleClassPushforward f) =
      VectorBundle.degree ((tangentBundle X).pullback (X := C.toVariety) f) :=
  degree_identity X C f D hD

theorem anticanonical_positive_iff (X : SmoothProjectiveVariety ℂ)
    (C : SmoothProjectiveCurve ℂ) (f : C.toScheme ⟶ X.toScheme)
    [f.IsOver (Spec (CommRingCat.of ℂ))] (D : CartierDivisor X.toVariety)
    (hD : CartierDivisor.IsCanonical X D) :
    (0 < intersectionNumber X (-D) (curveCycleClassPushforward f)) ↔
      0 < VectorBundle.degree ((tangentBundle X).pullback (X := C.toVariety) f) := by
  rw [anticanonical_degree X C f D hD]

/-- The intersection number is also the intrinsic section-divisor degree
of the determinant of the actual pulled-back tangent bundle. -/
theorem anticanonical_degree_spec (X : SmoothProjectiveVariety ℂ)
    (C : SmoothProjectiveCurve ℂ) (f : C.toScheme ⟶ X.toScheme)
    [f.IsOver (Spec (CommRingCat.of ℂ))] (D : CartierDivisor X.toVariety)
    (hD : CartierDivisor.IsCanonical X D) :
    HasCurveModuleDegree
      (⟨C.toScheme, C.toScheme ↘ Spec (CommRingCat.of ℂ)⟩ : AlgebraicGeometry.Proj.SchemeOver ℂ)
      (moduleExteriorPower C.toScheme ((tangentBundle X).pullback (X := C.toVariety) f).toModules
        ((tangentBundle X).pullback (X := C.toVariety) f).rank)
      (intersectionNumber X (-D) (curveCycleClassPushforward f)) := by
  rw [anticanonical_degree X C f D hD]
  exact VectorBundle.degree_spec _

end
end RationalCurves.JetAlgebra
