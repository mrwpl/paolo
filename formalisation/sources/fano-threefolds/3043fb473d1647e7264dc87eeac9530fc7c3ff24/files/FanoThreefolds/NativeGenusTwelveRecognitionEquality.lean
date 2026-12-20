import FanoThreefolds.NativeGenusTwelveRecognitionSmoothContainment
import FanoThreefolds.NativeGenusTwelveRecognitionSmoothAlong
import FanoThreefolds.NativeGenusTwelveRecognitionOpenImmersion
import FanoThreefolds.NativeGenusTwelveRecognitionConnected
import FanoThreefolds.NativeGenusTwelveConstructionGeometry
import FanoThreefolds.PanelEGenus

/-! The recovered linear system gives a closed immersion into the entire
isotropic scheme. Its canonical comparison propagates the marked Jacobian
minor, so the immersion is also open. Connectedness gives scheme equality. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open GenusTwelve (orderedDimension grassmannianIdeal sectionIdeal)
open PanelB.LinearSection (One embedding twistIso linearPart)
open PanelG.RegularCut (cutTwist cutTwistProduct cutTwistUnit)
open LowGenus GenusBound.GenericLine
open GenusTwelve.Family (total embed project)
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) [proj : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3)

section Inverse
open MonoidalCategory

@[instance_reducible] private noncomputable local instance canonicalTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

include dim in
private theorem canonical_of_polarization (j : Y ⟶ GenusTwelve.Plane k)
    (pol : cutTwist j 1 ≅ sheafDual (canonicalBundle s)) :
    Nonempty (canonicalBundle s ≅ cutTwist j (-1)) := by
  let W := canonicalBundle s
  let H := cutTwist j 1
  letI : MMP.Mori.IsVariety k s := proj.toIsVariety
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ W).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  let evaluate : sheafDual W ⊗ W ≅ 𝟙_ Y.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation Y.presheaf Y.ringCatSheaf.2 W)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation Y.presheaf Y.ringCatSheaf.2 W)
  let cancel : H ⊗ W ≅ 𝟙_ Y.Modules := whiskerRightIso pol W ≪≫ evaluate
  let negative : H ⊗ cutTwist j (-1) ≅ 𝟙_ Y.Modules :=
    cutTwistProduct j 1 (-1) 0 (by decide) ≪≫ cutTwistUnit j
  exact ⟨Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    Y.presheaf Y.ringCatSheaf.2 H W cancel ≪≫
    (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
      Y.presheaf Y.ringCatSheaf.2 H (cutTwist j (-1)) negative).symm⟩

end Inverse

include dim in
private theorem fills_isotropic [IsIntegral Y]
    (B : GenusTwelve.Net k) (good : GenusTwelve.Admissible B)
    (g : Y ⟶ total B) [IsClosedImmersion g] (fieldG : g ≫ project B = s)
    (pol : cutTwist (g ≫ embed B) 1 ≅ sheafDual (canonicalBundle s))
    (mark : Ordered.ThroughInitial (g ≫ embed B)) (reg : Ordered.RegularInitial B) :
    IsIso g := by
  have ds : Chart.base B g = s :=
    (Category.assoc g (embed B) (projToSpecCoeff k orderedDimension)).trans fieldG
  letI : IsProper s := isProper_of_isProjectiveMorphism s proj.isProjective
  letI : IsProper (Chart.base B g) := by rw [ds]; infer_instance
  letI : LocallyOfFinitePresentation (project B) := GenusTwelve.Family.presentation B
  have can : Nonempty (Chart.trivialization B g) := by
    change Nonempty (canonicalBundle (Chart.base B g) ≅ cutTwist (g ≫ embed B) (-1))
    rw [ds]
    exact canonical_of_polarization s dim _ pol
  obtain ⟨e⟩ := can
  have inc := Chart.smooth_along B g e mark reg
  letI : IsOpenImmersion g := Chart.open_of_smooth_along g (project B) dim inc
  letI : ConnectedSpace (total B) := Incidence.connected B good
  have clopen : IsClopen (Set.range g) :=
    ⟨g.isClosedEmbedding.isClosed_range,g.isOpenEmbedding.isOpen_range⟩
  have onto : Function.Surjective g := Set.range_eq_univ.mp (clopen.eq_univ (Set.range_nonempty g))
  exact (isIso_iff_isOpenImmersion_and_surjective g).mpr ⟨inferInstance,⟨onto⟩⟩

private theorem initial_kernel {P Q X : Scheme.{u}} (i : X ⟶ P) (e : P ⟶ Q) :
    e.ker ≤ (i ≫ e).ker := by
  rw [Scheme.Hom.ker_comp,← Scheme.IdealSheafData.map_bot e]
  exact (Scheme.IdealSheafData.map_gc e).monotone_u bot_le

set_option maxHeartbeats 680000 in
theorem presentation_of_embedded [IsIntegral Y] (v : AtVolume s dim 22)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) : Presentation s := by
  obtain ⟨B,p,hp,ind,good,lin,inside,mark,reg⟩ := intrinsic_marked_net s dim v i ci
  obtain ⟨L,indL,span,plane⟩ := linear_plane p hp
  let e := embedding p hp
  let j := i ≫ e
  have tri : j ≫ projToSpecCoeff k orderedDimension = s := (Category.assoc _ _ _).trans
    ((congrArg (i ≫ ·) plane.2.1).trans ci.1)
  let pol : cutTwist j 1 ≅ sheafDual (canonicalBundle s) :=
    ((Scheme.Modules.pullbackComp i e).app
      (twistingSheaf (polyGrading k orderedDimension) 1)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso (twistIso p hp 1) ≪≫ ci.2.1.some
  have basis := span.trans lin.symm
  have join := Ordered.section_join B e L basis plane
  have sub : sectionIdeal B ≤ j.ker := join.le.trans (sup_le inside (initial_kernel i e))
  have rest : LinearRestriction j B := linear_restriction s i ci p hp B lin
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (i ≫ embedding p hp))
  have kb : (embed B).ker = sectionIdeal B :=
    (GenusTwelve.familyIdeal B).ker_subschemeι.trans (GenusTwelve.familyIdeal_eq B)
  let g := IsClosedImmersion.lift (embed B) j (kb.le.trans sub)
  have fac : g ≫ embed B = j := IsClosedImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (g ≫ embed B) := fac.symm ▸ (inferInstance : IsClosedImmersion j)
  letI : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g (embed B)
  have fieldG : g ≫ project B = s := by
    unfold project
    rw [← Category.assoc,fac,tri]
  have through : Ordered.ThroughInitial (g ≫ embed B) := by rw [fac]; exact mark
  let q : cutTwist (g ≫ embed B) 1 ≅ sheafDual (canonicalBundle s) :=
    eqToIso (congrArg (fun h : Y ⟶ GenusTwelve.Plane k => cutTwist h 1) fac) ≪≫ pol
  letI : IsIso g := fills_isotropic s dim B good g fieldG q through reg
  have eq : j.ker = sectionIdeal B := (congrArg Scheme.Hom.ker fac).symm.trans
    ((Scheme.Hom.ker_comp_of_isIso g (embed B)).trans kb)
  exact ⟨B,i,e,j,L,ind,good,inferInstance,ci,indL,basis,plane,rfl,inferInstance,tri,eq,
    eq.trans join,GenusTwelve.suppliedIdentification_of_kernel j s B tri eq,⟨pol⟩,rest⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition
