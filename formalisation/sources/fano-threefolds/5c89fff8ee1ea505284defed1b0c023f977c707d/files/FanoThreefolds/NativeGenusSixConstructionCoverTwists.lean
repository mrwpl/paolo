import FanoThreefolds.PanelGRegularCutAdjunction
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImage
import StacksFrontier.AlgebraicGeometry.AffineMorphismEuler.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharDirectSum.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectionFormula (tensorRightInvertible pushforwardTensorRightNatIso)
open FanoThreefolds.PanelG.RegularCut (cutTwist cutTwistProduct cutTwistUnit cutTwistInvertible)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

@[instance_reducible] private noncomputable local instance coverTwistsMonoidal (Z : Scheme.{u}) :
    MonoidalCategory Z.Modules := Stacks.SheafOfModules.sheafTensorMonoidal Z.sheaf.obj Z.ringCatSheaf.2

variable {k : Type u} [Field k] {N : ℕ} {Y X : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (π : X ⟶ Y)

/-- The degree-one direct image determines every twist, including the structure
algebra in degree zero, by tensoring with the line of degree n−1. -/
noncomputable def projectionTwistSummands [IsAffineHom π]
    (split : (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj (cutTwist i 1)) ≅
      cutTwist i 1 ⊞ _root_.SheafOfModules.unit Y.ringCatSheaf) (n : ℤ) :
    (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj (cutTwist i n)) ≅
      cutTwist i n ⊞ cutTwist i (n-1) := by
  let T := cutTwist i
  let H := T 1
  let L := T (n-1)
  let HP := (Scheme.Modules.pullback π).obj H
  let G := tensorRightInvertible Y L
  letI : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 (cutTwistInvertible i (n-1))
  letI : G.IsEquivalence := Stacks.ProjectionFormula.isEquivalence_tensorRightInvertible Y L
  letI : G.Additive := Stacks.ProjectionFormula.additive_tensorRightInvertible Y L
  letI : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  let mul : H ⊗ L ≅ T n := cutTwistProduct i 1 (n-1) n (by omega)
  let up : HP ⊗ (Scheme.Modules.pullback π).obj L ≅ (Scheme.Modules.pullback π).obj (T n) :=
    (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso π H L).symm ≪≫
      (Scheme.Modules.pullback π).mapIso mul
  let O : Y.Modules := _root_.SheafOfModules.unit Y.ringCatSheaf
  let left : G.obj O ≅ L :=
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor Y.presheaf Y.ringCatSheaf.2 L
  exact (Scheme.Modules.pushforward π).mapIso up.symm ≪≫ (pushforwardTensorRightNatIso π L).app HP ≪≫
    G.mapIso split ≪≫ G.mapBiprod H O ≪≫ biprod.mapIso mul left

theorem projectionTwistCohomology [IsAffineHom π]
    (split : (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj (cutTwist i 1)) ≅
      cutTwist i 1 ⊞ _root_.SheafOfModules.unit Y.ringCatSheaf)
    (q : Y ⟶ Spec (.of k)) (n : ℤ) (a : ℕ) :
    Nonempty (cohomologyOverField k (π ≫ q) ((Scheme.Modules.pullback π).obj (cutTwist i n)) a ≃ₗ[k]
      cohomologyOverField k q (cutTwist i n) a × cohomologyOverField k q (cutTwist i (n-1)) a) := by
  let L := (Scheme.Modules.pullback π).obj (cutTwist i n)
  have hL : Stacks.Ample.IsInvertibleModule X L :=
    @isInvertible_pullbackObj Y X π (cutTwist i n) (cutTwistInvertible i n)
  let : L.IsQuasicoherent :=
    @Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule X L hL
  obtain ⟨sum⟩ := nonempty_cohomologyOverField_biprod_linearEquiv k q (cutTwist i n) (cutTwist i (n-1)) a
  exact ⟨((cohomologyOverFieldPushforwardIsoOfIsAffineHom k π q L a ≪≫
    cohomologyOverFieldIso k q (projectionTwistSummands i π split n) a).toLinearEquiv).trans sum⟩

end FanoThreefolds.PanelE.GenusSix.DirectionChart
