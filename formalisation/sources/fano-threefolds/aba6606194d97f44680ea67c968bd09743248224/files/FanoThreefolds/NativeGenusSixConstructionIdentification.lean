import FanoThreefolds.NativeGenusSixConstructionTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

namespace FanoThreefolds.PanelE.GenusSix

/-- The supplied embedding and the literal intersection are isomorphic over the
ambient projective space and the original field, with their actual polarizations. -/
theorem suppliedIdentification_of_kernel {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    [IsClosedImmersion j] (L : Fin 3 → polyGrading k 10 1) (Q : QuadraticSection L)
    (overField : j ≫ projToSpecCoeff k 10 = s) (hk : j.ker = sectionIdeal L Q) :
    SuppliedIdentification s j L Q := by
  let I := sectionIdeal L Q
  have same : I.subschemeι.ker = j.ker := I.ker_subschemeι.trans hk.symm
  let f := IsClosedImmersion.lift I.subschemeι j same.le
  letI : IsIso f := IsClosedImmersion.isIso_lift I.subschemeι j same
  let e : X ≅ I.subscheme := asIso f
  have triangle : e.hom ≫ I.subschemeι = j :=
    IsClosedImmersion.lift_fac I.subschemeι j same.le
  refine ⟨e, triangle, ?_, ?_⟩
  · rw [← Category.assoc, triangle, overField]
  · let T := twistingSheaf (polyGrading k 10) (1 : ℤ)
    exact ⟨(Scheme.Modules.pullbackComp e.hom I.subschemeι).app T ≪≫
      (Scheme.Modules.pullbackCongr triangle).app T⟩

end FanoThreefolds.PanelE.GenusSix
