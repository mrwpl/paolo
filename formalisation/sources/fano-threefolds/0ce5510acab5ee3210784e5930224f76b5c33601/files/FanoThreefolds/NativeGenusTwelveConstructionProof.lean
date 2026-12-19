import FanoThreefolds.NativeGenusTwelveConstructionPencilAdjunction

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelE.GenusTwelve
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Family
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (B : Net k)
    {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

/-- A single actual family link to the computed reference threefold. -/
theorem link {p q : Spec (.of k) ⟶ (baseOpen B).toScheme}
    (hp : p ≫ (baseOpen B).ι = parameterValue 0) (hq : q ≫ (baseOpen B).ι = parameterValue 1)
    (ker : j.ker = sectionIdeal B) : FamilyLink (Reference.object k) (embeddedObject j) := by
  let U := baseOpen B
  have ref := marked_zero B p hp
  have supplied := marked_one B q j hq ker
  letI := base_integral B p
  letI := smooth_map B
  letI : Smooth (lineToField k) := lineToField_smooth
  letI : IsSeparated (lineToField k) := inferInstanceAs (IsSeparated (Spec.map _))
  letI : QuasiCompact (lineToField k) := inferInstanceAs (QuasiCompact (Spec.map _))
  let D : FanoFamily U.toScheme (baseMap B) :=
    ⟨familySource B,familyMap B,SmoothOfRelativeDimension.smooth 3 _,proper_map B,
      fun t _ => fano_all B ref t⟩
  exact ⟨U.toScheme,baseMap B,D,p,q,inferInstance,
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ lineToField k)),
    inferInstanceAs (QuasiCompact (U.ι ≫ lineToField k)),
    inferInstanceAs (IsSeparated (U.ι ≫ lineToField k)),
    over_field B hp,over_field B hq,marked_iso B p (Reference.inclusion k) ref,
    marked_iso B q j supplied⟩

theorem model (ker : j.ker = sectionIdeal B)
    (sm : Smooth (j ≫ projToSpecCoeff k orderedDimension)) (dim : topologicalKrullDim X = 3) :
    ModelConclusion (j ≫ projToSpecCoeff k orderedDimension) j := by
  letI := sm
  obtain ⟨p,q,hp,hq⟩ := endpoints B j ker dim.le
  obtain ⟨can⟩ := canonical B j (marked_zero B p hp) (marked_one B q j hq ker)
  exact model_of_link j dim can (link B j hp hq ker)

end Family

/-- Smooth expected-dimensional common-isotropic threefolds have primitive
anticanonical Plücker polarization of degree twenty-two and genus twelve. -/
theorem genusTwelveConstructionStatement_proved : GenusTwelveConstructionStatement.{u} := by
  intro k _ _ _ X s j _ B _ overField image smooth dim
  refine ⟨suppliedIdentification_of_kernel j s B overField image,?_⟩
  subst s
  exact Family.model B j image smooth dim

end FanoThreefolds.PanelE.GenusTwelve
