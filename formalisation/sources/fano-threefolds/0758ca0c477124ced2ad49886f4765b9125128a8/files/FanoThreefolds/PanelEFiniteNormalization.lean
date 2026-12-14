import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FunctionFieldDegree
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

open AlgebraicGeometry CategoryTheory

universe u

namespace FanoThreefolds.PanelE

private theorem finiteChart_nonempty {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsDominant f] [IsFinite f] (U : Y.Opens) [hu : Nonempty U] : Nonempty (f ⁻¹ᵁ U) := by
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  let y := Classical.choice hu
  obtain ⟨x,hx⟩ := f.surjective y.1
  exact ⟨⟨x, show f x ∈ U from hx.symm ▸ y.2⟩⟩

/-- The inverse image of a nonempty affine open under a finite dominant morphism
has exactly the sections integral over the target chart, inside the actual
function field of the normal source. -/
theorem finiteNormalChart_germs {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsNormal X] (f : X ⟶ Y) [IsDominant f] [IsFinite f]
    (U : Y.Opens) (aff : IsAffineOpen U) [hu : Nonempty U] :
    letI := ((dominantFunctionFieldMap f).comp (Y.germToFunctionField U).hom).toAlgebra
    letI : Nonempty (f ⁻¹ᵁ U) := finiteChart_nonempty f U
    Set.range (X.germToFunctionField (f ⁻¹ᵁ U)).hom =
      {z : X.functionField | _root_.IsIntegral Γ(Y,U) z} := by
  classical
  let V := f ⁻¹ᵁ U
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  let y := Classical.choice hu
  obtain ⟨x,hx⟩ := f.surjective y.1
  have mem : x ∈ V := by change f x ∈ U; rw [hx]; exact y.2
  letI : Nonempty V := ⟨⟨x,mem⟩⟩
  letI := ((dominantFunctionFieldMap f).comp (Y.germToFunctionField U).hom).toAlgebra
  letI := (f.app U).hom.toAlgebra
  letI : IsScalarTower Γ(Y,U) Γ(X,V) X.functionField := .of_algebraMap_eq fun r => by
    change dominantFunctionFieldMap f ((Y.germToFunctionField U).hom r) =
      (X.germToFunctionField V).hom ((f.app U).hom r)
    simpa only [V, Scheme.Hom.appLE_eq_app] using
      dominantFunctionFieldMap_germToFunctionField_of_mem f x U mem V mem le_rfl r
  letI : IsDomain Γ(X,V) := IsIntegral.component_integral V
  letI : IsFractionRing Γ(X,V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V (aff.preimage f)
  letI : IsIntegrallyClosed Γ(X,V) :=
    (isNormal_iff_forall_affineOpen_normal X).mp inferInstance ⟨V, aff.preimage f⟩ inferInstance
  letI : Algebra.IsIntegral Γ(Y,U) Γ(X,V) :=
    ⟨(f.finite_app U aff).to_isIntegral⟩
  have hcl : IsIntegralClosure Γ(X,V) Γ(Y,U) X.functionField := inferInstance
  ext z
  exact (IsIntegralClosure.isIntegral_iff (A := Γ(X,V))).symm

/-- When the finite morphism has degree one, that same ambient field is the
fraction field of the actual target chart, through pullback at the generic point. -/
theorem degreeOneChart_fractionField {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] [IsFinite f] (d : degreeOver f = 1)
    (U : Y.Opens) (aff : IsAffineOpen U) [hu : Nonempty U] :
    letI := ((dominantFunctionFieldMap f).comp (Y.germToFunctionField U).hom).toAlgebra
    IsFractionRing Γ(Y,U) X.functionField := by
  letI := (dominantFunctionFieldMap f).toAlgebra
  have sur := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (show Module.finrank Y.functionField X.functionField = 1 from d)
  letI := ((dominantFunctionFieldMap f).comp (Y.germToFunctionField U).hom).toAlgebra
  letI : IsFractionRing Γ(Y,U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U aff
  let h : Y.functionField →ₐ[Γ(Y,U)] X.functionField :=
    { dominantFunctionFieldMap f with commutes' := fun _ => rfl }
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective h sur)

end FanoThreefolds.PanelE
