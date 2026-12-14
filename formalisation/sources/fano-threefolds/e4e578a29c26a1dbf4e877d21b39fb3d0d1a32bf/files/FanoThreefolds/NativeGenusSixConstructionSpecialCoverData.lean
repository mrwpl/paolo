import FanoThreefolds.NativeGenusSixConstructionSpecialSource
import FanoThreefolds.NativeGenusSixConstructionSpecialPushforwardLine
import FanoThreefolds.NativeGenusSixConstructionSpecialSmoothBase
import FanoThreefolds.PanelBSuppliedGrassmannianSection
import StacksFrontier.AlgebraicGeometry.RelativeProjChain.EventualBijective
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

private noncomputable def precompPushPull {X Z Y : Scheme.{u}} (a : X ≅ Z) (f : Z ⟶ Y) (H : Y.Modules) :
    (Scheme.Modules.pushforward (a.hom ≫ f)).obj ((Scheme.Modules.pullback (a.hom ≫ f)).obj H) ≅
      (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj H) := by
  let N := (Scheme.Modules.pullback f).obj H
  let unit := (Scheme.Modules.pullbackPushforwardAdjunction a.hom).unit.app N
  letI : IsIso unit := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app a.hom N
  exact (Scheme.Modules.pushforward (a.hom ≫ f)).mapIso ((Scheme.Modules.pullbackComp a.hom f).app H).symm ≪≫
    ((Scheme.Modules.pushforwardComp a.hom f).app ((Scheme.Modules.pullback a.hom).obj N)).symm ≪≫
    (Scheme.Modules.pushforward f).mapIso (asIso unit).symm

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- A single projection on the original supplied source realizes the polarized double cover,
the degree-five Grassmannian target and the splitting of the degree-one direct image. -/
theorem special_cover_with_splitting {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L) (ind : LinearIndependent k L)
    (overField : j ≫ projToSpecCoeff k 10 = s) (image : j.ker = sectionIdeal L Q)
    (dimX : topologicalKrullDim X = 3) (inPlane : Vertex.point k ∈ (linearIdeal L).support) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (π : X ⟶ Y),
      IsClosedImmersion i ∧ PanelB.DegreeFiveConclusion i ∧ π ≫ i ≫ projToSpecCoeff k 9 = s ∧
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 ∧
      Nonempty ((Scheme.Modules.pullback π).obj (cutTwist i 1) ≅ cutTwist j 1) ∧
      Nonempty ((Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj (cutTwist i 1)) ≅
        cutTwist i 1 ⊞ _root_.SheafOfModules.unit Y.ringCatSheaf) := by
  obtain ⟨b, hb, e, _, F, tri, _, _, cut, hc⟩ :=
    Coordinates.exists_special_plane_quadric_with_nonzero_leading_coefficient s j L Q ind image dimX.le inPlane
  let G := pluckerForms b
  let Y := (closedQuadrics G).subscheme
  let d := dirIncl G
  let H := cutTwist d 1
  let f := specialProjection G F hc
  obtain ⟨a, _, field, twists⟩ := specialSource_of_coordinates s j L Q overField image b hb e tri F cut
  let π := a.hom ≫ f
  obtain ⟨β, _⟩ := specialProjection_polarized G F hc
  obtain ⟨θ⟩ := twists 1
  obtain ⟨ψ⟩ := specialProjection_hyperplane_pushforward G F hc
  let O := _root_.SheafOfModules.unit Y.ringCatSheaf
  have pol : (Scheme.Modules.pullback π).obj H ≅ cutTwist j 1 :=
    ((Scheme.Modules.pullbackComp a.hom f).app H).symm ≪≫ (Scheme.Modules.pullback a.hom).mapIso β ≪≫ θ
  have split : (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj H) ≅ H ⊞ O :=
    precompPushPull a f H ≪≫ (Scheme.Modules.pushforward f).mapIso β ≪≫ ψ
  obtain ⟨i, hi, base, ⟨line⟩, rows, independent, kernel⟩ :=
    hasDegreeFivePresentation_of_spanningPfaffians (d ≫ projToSpecCoeff k 6) H d rfl ⟨Iso.refl H⟩ b hb
      ((closedQuadrics G).ker_subschemeι.trans ((pluckerSliceIdeal b hb).symm.trans (pfaffianIdeal_comap b hb)))
  letI : IsClosedImmersion i := hi
  let q := i ≫ projToSpecCoeff k 9
  have triangle : π ≫ q = s := (congrArg (fun m => π ≫ m) base).trans
    ((Category.assoc a.hom f (d ≫ projToSpecCoeff k 6)).trans
      ((congrArg (fun m => a.hom ≫ m) (specialProjection_over G F hc)).trans field))
  letI rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 :=
    Stacks.Morphisms.isFiniteLocallyFreeOfRank_precomp a f (specialProjection_rank_two G F hc)
  letI : IsFinite π := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank π 2
  letI : Surjective π := Stacks.Morphisms.surjective_of_isFiniteLocallyFreeOfRank π 2 (by decide)
  letI : Flat π := Stacks.Morphisms.flat_of_isFiniteLocallyFreeOfRank π 2
  letI : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (i ≫ projToSpecCoeff k 9))
  letI : Smooth (π ≫ q) := (congrArg Smooth triangle).mpr (inferInstance : Smooth s)
  have baseResult := PanelB.smoothDegreeFiveSectionStatement_proved k Y i rows independent kernel
    (smooth_base_of_flat_surjective π q) ((topologicalKrullDim_eq_of_isIntegralHom_of_surjective π).symm.trans dimX)
  let up := (Scheme.Modules.pullback π).mapIso line
  exact ⟨Y, i, π, hi, baseResult, triangle, rank, ⟨up ≪≫ pol⟩,
    ⟨(Scheme.Modules.pushforward π).mapIso up ≪≫ split ≪≫ biprod.mapIso line.symm (Iso.refl O)⟩⟩

end FanoThreefolds.PanelE.GenusSix.DirectionChart
