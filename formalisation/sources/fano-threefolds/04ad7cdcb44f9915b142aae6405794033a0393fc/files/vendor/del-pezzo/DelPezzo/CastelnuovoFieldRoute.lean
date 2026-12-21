import DelPezzo.VanishingConventions
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.DeRham.CoherentDirectImage
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.BaseChange
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.FieldExtension
import StacksFrontier.AlgebraicGeometry.RelativeSpec.AlgebraSheafMultiplication
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Additivity

open CategoryTheory AlgebraicGeometry

universe u

namespace DelPezzo

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X Y : Scheme.{u}}
    (g : Y ⟶ X) (sY : Y ⟶ Spec (.of K)) (sX : X ⟶ Spec (.of k))
    (sq : IsPullback g sY sX (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include sq

/-- The actual tensor square of relative two-forms commutes with scalar extension. -/
noncomputable def bicanonicalBundle_fieldExtensionIso :
    (Scheme.Modules.pullback g).obj (bicanonicalBundle sX) ≅ bicanonicalBundle sY := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let f := Scheme.Hom.relativeDifferentialFormsMap g sX sY j sq.w 2
  have hf : IsIso f := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_isPullback g sX sY j sq 2
  let e := @asIso _ _ _ _ f hf
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf
  exact pullbackTensorObjIso g (canonicalBundle sX) (canonicalBundle sX) ≪≫
    (T.obj ((Scheme.Modules.pullback g).obj (canonicalBundle sX))).mapIso e ≪≫
    (T.mapIso e).app (canonicalBundle sY)

/-- Finite-dimensional proper coherent cohomology vanishes precisely when its scalar
extension vanishes, for any sheaf identified with its pullback in the given square. -/
theorem coherentCohomology_subsingleton_iff_fieldExtension [IsProper sX]
    (F : X.Modules) [hF : F.IsCoherent] (G : Y.Modules) [G.IsCoherent]
    (e : (Scheme.Modules.pullback g).obj F ≅ G) (i : ℕ) :
    Subsingleton (cohomologyOverField k sX F i) ↔
      Subsingleton (cohomologyOverField K sY G i) := by
  letI : IsProper sY := MorphismProperty.of_isPullback sq (inferInstance : IsProper sX)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : F.IsQuasicoherent :=
    ((Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_iff_isQuasicoherent_and_isFiniteType
      F).mp hF).1
  letI := finiteDimensional_cohomologyOverField_of_isProper k sX F i
  letI := finiteDimensional_cohomologyOverField_of_isProper K sY G i
  have rank := (finrank_cohomologyOverField_eq_of_iso K sY e i).symm.trans
    (finrank_cohomologyOverField_baseChange_field k K g sY sX sq F i)
  rw [← Module.finrank_zero_iff (R := k), ← Module.finrank_zero_iff (R := K), rank]

/-- Irregularity vanishing and actual bicanonical-section vanishing descend and ascend
together along any field extension. Properness suffices for the two comparisons. -/
theorem castelnuovoVanishings_iff_fieldExtension [IsProper sX] :
    (Subsingleton (cohomologyOverField k sX (SheafOfModules.unit X.ringCatSheaf) 1) ∧
      Subsingleton ((bicanonicalBundle sX).val.obj (Opposite.op (⊤ : X.Opens)))) ↔
    (Subsingleton (cohomologyOverField K sY (SheafOfModules.unit Y.ringCatSheaf) 1) ∧
      Subsingleton ((bicanonicalBundle sY).val.obj (Opposite.op (⊤ : Y.Opens)))) := by
  letI : IsProper sY := MorphismProperty.of_isPullback sq (inferInstance : IsProper sX)
  letI uX := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k sX
  letI uY := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit K sY
  letI : (bicanonicalBundle sX).IsCoherent :=
    Stacks.RelativeSpec.AlgebraSheaf.isCoherent_tensorSquare (canonicalBundle sX) uX
      (Scheme.Hom.isCoherent_relativeDifferentialForms sX 2)
  letI : (bicanonicalBundle sY).IsCoherent :=
    Stacks.RelativeSpec.AlgebraSheaf.isCoherent_tensorSquare (canonicalBundle sY) uY
      (Scheme.Hom.isCoherent_relativeDifferentialForms sY 2)
  refine and_congr (coherentCohomology_subsingleton_iff_fieldExtension g sY sX sq
    (SheafOfModules.unit X.ringCatSheaf) (SheafOfModules.unit Y.ringCatSheaf)
    (Scheme.Modules.pullbackUnitIso g) 1) ?_
  exact (cohomology_zero_subsingleton_iff_sections sX _).symm.trans
    ((coherentCohomology_subsingleton_iff_fieldExtension g sY sX sq _ _
      (bicanonicalBundle_fieldExtensionIso g sY sX sq) 0).trans
        (cohomology_zero_subsingleton_iff_sections sY _))

end DelPezzo
