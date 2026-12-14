import FanoThreefolds.NativeGenusSixConstructionCoverTwists
import FanoThreefolds.RecognitionSectionsCohomology
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.GlobalFunctions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelG.RegularCut (cutTwist cutTwistProduct cutTwistUnit cutTwistInvertible)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

@[instance_reducible] private noncomputable local instance coverRanksMonoidal (Z : Scheme.{u}) :
    MonoidalCategory Z.Modules := Stacks.SheafOfModules.sheafTensorMonoidal Z.sheaf.obj Z.ringCatSheaf.2

attribute [local instance] cutTwistInvertible recognitionDivisorInvertible

variable {k : Type u} [Field k] {N : ℕ} {Y : Scheme.{u}}
  (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N))

noncomputable def inverseCutTwist (a : ℤ) : cutTwist i (-a) ≅ sheafDual (cutTwist i a) :=
  Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf Y.presheaf Y.ringCatSheaf.2
    (cutTwist i a) (cutTwist i (-a)) (cutTwistProduct i a (-a) 0 (by omega) ≪≫ cutTwistUnit i)

variable {X : Scheme.{u}} (π : X ⟶ Y) [IsAffineHom π]
  (split : (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj (cutTwist i 1)) ≅
    cutTwist i 1 ⊞ _root_.SheafOfModules.unit Y.ringCatSheaf)
  (q : Y ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q] [IsProper q]
  (d : topologicalKrullDim Y = 3)

include π split q d

/-- The summand of degree −1 has no global sections. The degree-zero functions
therefore all come from the connected degree-five base. -/
theorem connected_of_hyperplane_splitting [IsAlgClosed k] [CharZero k] [IsIntegral Y]
    (ample : Scheme.Modules.IsAmple Y (cutTwist i 1)) : ConnectedSpace X := by
  let T := cutTwist i
  have hzero : Module.finrank k (cohomologyOverField k q (T 0) 0) = 1 :=
    (finrank_cohomologyOverField_eq_of_iso k q (cutTwistUnit i) 0).trans (recognitionConstantRank q)
  let : FiniteDimensional k (cohomologyOverField k q (T 0) 0) := Module.finite_of_finrank_eq_succ hzero
  let : Subsingleton (cohomologyOverField k q (T (-1)) 0) :=
    recognitionNegativeCohomology q d (T 1) ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Y (T 1)).1 ample)
      (inverseCutTwist i 1) 0 (by decide)
  obtain ⟨sum⟩ := projectionTwistCohomology i π split q 0 0
  let O : X.Modules := _root_.SheafOfModules.unit X.ringCatSheaf
  let up : (Scheme.Modules.pullback π).obj (T 0) ≅ O :=
    (Scheme.Modules.pullback π).mapIso (cutTwistUnit i) ≪≫ pullbackObjUnitIsoUnit π
  have h := sum.finrank_eq
  rw [show (0 : ℤ)-1 = -1 by decide] at h
  have rank : Module.finrank k (cohomologyOverField k (π ≫ q) O 0) = 1 := by
    refine (finrank_cohomologyOverField_eq_of_iso k (π ≫ q) up 0).symm.trans (h.trans ?_)
    change Module.finrank k (cohomologyOverField k q (T 0) 0 × cohomologyOverField k q (T (-1)) 0) = 1
    rw [Module.finrank_prod, Module.finrank_zero_of_subsingleton (M := cohomologyOverField k q (T (-1)) 0),
      add_zero, hzero]
  let : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (π ≫ q).appTop) :=
    isIso_globalSections_of_finrank_cohomologyOverField_unit_zero_eq_one (π ≫ q) rank
  exact connectedSpace_of_isIso_globalSections k (π ≫ q)

/-- Serre duality on a threefold with canonical line O(−2), combined with the two
summands of each twist, gives the index-one reflection on the double cover. -/
theorem cover_top_reflection (canonical : canonicalBundle q ≅ cutTwist i (-2)) (n : ℤ) :
    Module.finrank k (cohomologyOverField k (π ≫ q) ((Scheme.Modules.pullback π).obj (cutTwist i (-(n+1)))) 3) =
      Module.finrank k (cohomologyOverField k (π ≫ q) ((Scheme.Modules.pullback π).obj (cutTwist i n)) 0) := by
  let T := cutTwist i
  letI (a : ℤ) : (T a).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k q _
  letI (a : ℤ) (j : ℕ) := finiteDimensional_cohomologyOverField_of_isProper k q (T a) j
  have reflect (a : ℤ) : Module.finrank k (cohomologyOverField k q (T a) 3) =
      Module.finrank k (cohomologyOverField k q (T (-2-a)) 0) := by
    let inv : T a ≅ sheafDual (T (-a)) :=
      Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf Y.presheaf Y.ringCatSheaf.2
        (T (-a)) (T a) (cutTwistProduct i (-a) a 0 (by omega) ≪≫ cutTwistUnit i)
    exact recognitionSerreTopRank q d (T (-a)) inv
      (whiskerRightIso canonical (T (-a)) ≪≫ cutTwistProduct i (-2) (-a) (-2-a) (by omega))
  obtain ⟨upper⟩ := projectionTwistCohomology i π split q (-(n+1)) 3
  obtain ⟨lower⟩ := projectionTwistCohomology i π split q n 0
  rw [upper.finrank_eq, lower.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    reflect (-(n+1)), reflect (-(n+1)-1)]
  rw [show -2 - -(n+1) = n-1 by omega, show -2 - (-(n+1)-1) = n by omega, add_comm]

end FanoThreefolds.PanelE.GenusSix.DirectionChart
