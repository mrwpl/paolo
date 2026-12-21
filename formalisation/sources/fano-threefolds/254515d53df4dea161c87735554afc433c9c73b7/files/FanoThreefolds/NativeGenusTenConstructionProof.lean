import FanoThreefolds.NativeGenusTenConstructionAssembly

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusTen
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Equality of ideal sheaves identifies the supplied embedding, base map and
polarization with those on the literal section of the split adjoint variety. -/
theorem suppliedIdentification_of_kernel {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [IsClosedImmersion j] (L : Fin 2 → polyGrading k 13 1)
    (overField : j ≫ projToSpecCoeff k 13 = s) (hk : j.ker = sectionIdeal L) :
    SuppliedIdentification s j L := by
  let I := sectionIdeal L
  have same : I.subschemeι.ker = j.ker := I.ker_subschemeι.trans hk.symm
  let f := IsClosedImmersion.lift I.subschemeι j same.le
  letI : IsIso f := IsClosedImmersion.isIso_lift I.subschemeι j same
  let e : X ≅ I.subscheme := asIso f
  have triangle : e.hom ≫ I.subschemeι = j :=
    IsClosedImmersion.lift_fac I.subschemeι j same.le
  refine ⟨e, triangle, ?_, ?_⟩
  · rw [← Category.assoc, triangle, overField]
  · let T := twistingSheaf (polyGrading k 13) (1 : ℤ)
    exact ⟨(Scheme.Modules.pullbackComp e.hom I.subschemeι).app T ≪≫
      (Scheme.Modules.pullbackCongr triangle).app T⟩

/-- The supplied smooth threefold has its restricted hyperplane as primitive
anticanonical polarization, of degree eighteen and genus ten. -/
theorem genusTenConstructionStatement_proved : GenusTenConstructionStatement.{u} := by
  intro k _ _ _ X s j _ L _ overField image smooth dim
  refine ⟨suppliedIdentification_of_kernel s j L overField image, ?_⟩
  subst s
  exact Adjoint.model j L image smooth dim

end FanoThreefolds.PanelE.GenusTen
