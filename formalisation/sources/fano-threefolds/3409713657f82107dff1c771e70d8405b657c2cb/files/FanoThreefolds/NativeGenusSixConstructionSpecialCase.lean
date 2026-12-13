import FanoThreefolds.NativeGenusSixConstructionSpecialInvariants
import FanoThreefolds.NativeGenusSixConstructionSpecialNorm
import FanoThreefolds.NativeGenusSixConstructionTarget
import FanoThreefolds.CubicTransport

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u

namespace FanoThreefolds.PanelE.GenusSix

open DirectionChart

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- The integral hyperplane class on the actual degree-five direction section
generates twice the Picard group of the supplied special quadratic sheet. -/
private theorem twice_class_of_special_coordinates {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s] [proj : IsProjectiveVariety k s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (cutTwist j 1))
    (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤)
    (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)
    (a : X ≅ (closedQuadrics (fullForms (pluckerForms b) F)).subscheme)
    (field : a.hom ≫ sheetIncl (pluckerForms b) F ≫ projToSpecCoeff k 7 = s)
    (twist : (Scheme.Modules.pullback a.hom).obj (cutTwist (sheetIncl (pluckerForms b) F) 1) ≅ cutTwist j 1)
    (dimX : topologicalKrullDim X = 3) :
    ∀ x : X.picardGroup, ∃ n : ℤ, (2:ℤ) • x = n • X.picardClass (cutTwist j 1) hH := by
  let G := pluckerForms b
  let Y := (closedQuadrics G).subscheme
  let d := dirIncl G
  let B := cutTwist d 1
  let π := specialProjection G F hc
  let p := a.inv ≫ s
  obtain ⟨projZ, _, dimZ⟩ := threefoldGeometryOverIso a.symm p s rfl proj dimX
  letI : IsProjectiveVariety k p := projZ
  letI : Smooth p := inferInstanceAs (Smooth (a.inv ≫ s))
  have structural : sheetIncl G F ≫ projToSpecCoeff k 7 = p :=
    (a.inv_hom_id_assoc _).symm.trans (congrArg (fun m => a.inv ≫ m) field)
  obtain ⟨i, hi, base, ⟨line⟩, rows, independent, kernel⟩ :=
    hasDegreeFivePresentation_of_spanningPfaffians (d ≫ projToSpecCoeff k 6) B d rfl ⟨Iso.refl B⟩ b hb
      ((closedQuadrics G).ker_subschemeι.trans ((pluckerSliceIdeal b hb).symm.trans (pfaffianIdeal_comap b hb)))
  letI : IsClosedImmersion i := hi
  let q := i ≫ projToSpecCoeff k 9
  obtain ⟨finite, flat, onto⟩ := specialProjection_finite_flat_surjective G F hc
  letI : IsFinite π := finite
  letI : Flat π := flat
  letI : Surjective π := onto
  letI : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (i ≫ projToSpecCoeff k 9))
  have triangle : π ≫ q = p :=
    (congrArg (fun m => π ≫ m) base).trans ((specialProjection_over G F hc).trans structural)
  letI : Smooth (π ≫ q) := (congrArg Smooth triangle).mpr (inferInstance : Smooth p)
  have v5 := PanelB.smoothDegreeFiveSectionStatement_proved k Y i rows independent kernel
    (smooth_base_of_flat_surjective π q) ((topologicalKrullDim_eq_of_isIntegralHom_of_surjective π).symm.trans dimZ)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hB, genB, _⟩ := v5
  obtain ⟨native, _⟩ := specialProjection_polarized G F hc
  let pol : (Scheme.Modules.pullback (a.hom ≫ π)).obj (cutTwist i 1) ≅ cutTwist j 1 :=
    ((Scheme.Modules.pullbackComp a.hom π).app _).symm ≪≫
      (Scheme.Modules.pullback a.hom).mapIso ((Scheme.Modules.pullback π).mapIso line ≪≫ native) ≪≫ twist
  exact twice_to_supplied a π (cutTwist i 1) hB genB.surjective (cutTwist j 1) hH pol
    (special_twice_is_pullback G F hc p dimZ)

/-- All supplied-model invariants in the vertex-containing case, including integral
Picard generation by the original hyperplane, numerical Picard number and exact index. -/
theorem special_modelConclusion {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L) (ind : LinearIndependent k L)
    (overField : j ≫ projToSpecCoeff k 10 = s) (image : j.ker = sectionIdeal L Q)
    (dimX : topologicalKrullDim X = 3) (inPlane : Vertex.point k ∈ (linearIdeal L).support) :
    ModelConclusion s j := by
  obtain ⟨projX, sm, intX, d, properX, hH, hw, ha, can, anti, ample, ampleA, cube, vol, genus, idx⟩ :=
    special_polarization_invariants s j L Q ind overField image dimX inPlane
  letI : IsProjectiveVariety k s := projX
  letI : IsIntegral X := intX
  letI : IsProper s := properX
  letI : Stacks.Ample.IsInvertibleModule X (cutTwist j 1) := hH
  letI : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s)) := ha
  let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ (cutTwist j 1)).2 hH
  obtain ⟨b, hb, e, _, F, tri, _, _, cut, hc⟩ :=
    Coordinates.exists_special_plane_quadric_with_nonzero_leading_coefficient s j L Q ind image d.le inPlane
  obtain ⟨a, _, field, twists⟩ := specialSource_of_coordinates s j L Q overField image b hb e tri F cut
  obtain ⟨twist⟩ := twists 1
  have twice := twice_class_of_special_coordinates s j h b hb F hc a field twist d
  obtain ⟨gen, rho⟩ := picard_of_twice_in_degree_ten_hyperplane s d (cutTwist j 1) ample ampleA cube twice
  exact ⟨projX, sm, intX, d, properX, hH, hw, ha, can, anti, ample, ampleA, cube, vol, genus, h, gen, rho, idx⟩

end FanoThreefolds.PanelE.GenusSix

