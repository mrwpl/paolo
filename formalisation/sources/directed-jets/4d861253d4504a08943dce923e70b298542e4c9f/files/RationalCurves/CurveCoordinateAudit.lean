import RationalCurves.ImageFieldMap

/-! Injection of the actual image field over K into K(t). -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}


variable {A : d.Chart n r} (T : A.Parametrization) [IsProper (overField K X)]

local instance filled (Y : Scheme.{u}) [Nonempty Y] :
    Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y,trivial⟩⟩

theorem generic_map_expanded :
    ∃ φ : T.curve.carrier.functionField →+* RatFunc K,
      Function.Injective φ ∧
      (∀ a : K, φ (T.curve.carrier.germToFunctionField ⊤
        (fieldOn K (⊤ : T.curve.carrier.Opens) a)) = algebraMap K (RatFunc K) a) ∧
      (∃ y, ∀ a : K, φ y ≠ algebraMap K (RatFunc K) a) ∧
      ∀ s : Γ(X,A.target),
        φ (T.curve.carrier.germToFunctionField T.openCurve ((T.curve.ι.app A.target) s)) =
          genericValue T.np (T.pull s) :=
  ⟨T.toRat,T.toRat.injective,T.toRat_field,T.toRat_varies,T.generic_pull⟩

#check generic_map_expanded
#check Chart.Parametrization.reads
#check Chart.Parametrization.faithful
#print axioms AffinePoint.dominant_read
#print axioms Cone.Data.Chart.Parametrization.openCurve
#print axioms Cone.Data.Chart.Parametrization.affine_curve
#print axioms Cone.Data.Chart.Parametrization.toOpen
#print axioms Cone.Data.Chart.Parametrization.toOpen_comp
#print axioms Cone.Data.Chart.Parametrization.inside
#print axioms Cone.Data.Chart.Parametrization.dominant_open
#print axioms Cone.Data.Chart.Parametrization.readCurve
#print axioms Cone.Data.Chart.Parametrization.faithful
#print axioms Cone.Data.Chart.Parametrization.reads
#print axioms Extension.genericValue
#print axioms Extension.genericValue_apply
#print axioms Extension.genericValue_inj
#print axioms Cone.Data.Chart.Parametrization.reader
#print axioms Cone.Data.Chart.Parametrization.faithful_reader
#print axioms Cone.Data.Chart.Parametrization.toRat
#print axioms Cone.Data.Chart.Parametrization.toRat_apply
#print axioms Cone.Data.Chart.Parametrization.onImage
#print axioms Cone.Data.Chart.Parametrization.generic_pull
#print axioms Cone.Data.Chart.constantsAt
#print axioms Cone.Data.Chart.constants_on
#print axioms Cone.Data.Chart.Parametrization.image_field
#print axioms Cone.Data.Chart.Parametrization.base_generic
#print axioms Cone.Data.Chart.Parametrization.toRat_field
#print axioms Cone.Data.Chart.Parametrization.toRat_varies
#print axioms generic_map_expanded
end
end RationalCurves
