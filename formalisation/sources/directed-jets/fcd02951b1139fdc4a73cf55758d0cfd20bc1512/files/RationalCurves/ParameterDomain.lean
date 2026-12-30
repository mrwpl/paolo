import RationalCurves.ParameterImage
import RationalCurves.DominantReader

/-! The affine arc gives a dominant map to the actual curve.
Read its regular functions on the same chart. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open AffinePoint Extension
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

namespace Parametrization
variable {A} (T : A.Parametrization)
variable [IsProper (overField K X)]

abbrev openCurve := T.curve.ι ⁻¹ᵁ A.target

theorem affine_curve : IsAffineOpen T.openCurve := A.target_affine.preimage _

abbrev toOpen := Extension.inclusion T.p ≫ T.toCurve

theorem toOpen_comp : T.toOpen ≫ T.curve.ι = point A.target_affine T.pull := by
  rw [toOpen,Category.assoc,T.factors,T.diagram]

theorem inside : ⊤ ≤ T.toOpen ⁻¹ᵁ T.openCurve := by
  rw [openCurve,← Scheme.Hom.comp_preimage,T.toOpen_comp]
  exact lands _ _

theorem dominant_open : IsDominant T.toOpen := by
  letI : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral
  have : IsDomain (Localization.Away T.p) := Localization.Away.isDomain T.np
  have : Nonempty (patch T.p) := inferInstanceAs (Nonempty (PrimeSpectrum (Localization.Away T.p)))
  have : IsDominant (Extension.inclusion T.p) :=
    ⟨(Extension.inclusion T.p).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := T.onto
  exact inferInstanceAs (IsDominant (Extension.inclusion T.p ≫ T.toCurve))

instance has_point : Nonempty T.openCurve :=
  ⟨⟨T.toOpen (T.o (⊥ : PrimeSpectrum K)),T.inside (show T.o (⊥ : PrimeSpectrum K) ∈ ⊤ from trivial)⟩⟩

def readCurve : Γ(T.curve.carrier,T.openCurve) →+* Localization.Away T.p := read T.toOpen T.inside

theorem faithful : Function.Injective T.readCurve := by
  have := T.dominant_open
  exact dominant_read T.affine_curve _ T.inside

theorem reads :
    T.readCurve.comp (T.curve.ι.app A.target).hom = T.pull := by
  apply point_inj A.target_affine
  have h := along T.affine_curve T.curve.ι A.target_affine le_rfl T.readCurve
  rw [readCurve,point_read,T.toOpen_comp] at h
  simp only [openCurve,Scheme.Hom.appLE_eq_app] at h
  exact h.symm

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
