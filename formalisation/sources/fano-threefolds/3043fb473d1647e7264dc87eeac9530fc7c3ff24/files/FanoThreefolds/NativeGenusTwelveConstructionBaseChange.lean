import FanoThreefolds.NativeGenusTwelveConstructionPresentation
import FanoThreefolds.ClaudeGenusEightExistenceUnit04
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Family
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R S : Type u} [CommRing R] [CommRing S]

abbrev total (B : Net R) := (familyIdeal B).subscheme
abbrev embed (B : Net R) := (familyIdeal B).subschemeι
abbrev project (B : Net R) := embed B ≫ projToSpecCoeff R orderedDimension
abbrev changePlane (h : R →+* S) := projModelMap orderedDimension h
abbrev changeBase (h : R →+* S) := Spec.map (CommRingCat.ofHom h)

theorem proper (B : Net R) : IsProper (project B) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R orderedDimension
  dsimp only [project,embed]
  infer_instance

theorem presentation [IsNoetherianRing R] (B : Net R) :
    LocallyOfFinitePresentation (project B) := by
  letI : Smooth (projToSpecCoeff R orderedDimension) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R orderedDimension
  letI : IsLocallyNoetherian (AmbientPlane R) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff R orderedDimension)
  dsimp only [project,embed]
  infer_instance

theorem twistLine (R : Type u) [CommRing R] :
    Stacks.Ample.IsInvertibleModule (AmbientPlane R)
      (twistingSheaf (polyGrading R orderedDimension) 1) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R orderedDimension) 1
attribute [local instance] twistLine

abbrev line (B : Net R) := (Scheme.Modules.pullback (embed B)).obj
  (twistingSheaf (polyGrading R orderedDimension) 1)

theorem line_inv (B : Net R) : Stacks.Ample.IsInvertibleModule (total B) (line B) :=
  isInvertible_pullbackObj (embed B) _

theorem ambient_comap (h : R →+* S) :
    (ambientIdeal R).comap (changePlane h) = ambientIdeal S := by
  have eq : changePlane h ≫ orderedProjection R = orderedProjection S := by
    rw [orderedProjection,orderedProjection,
      Stacks.ProjectiveCohomology.coordinateProjMap_eq_projModelMap,
      Stacks.ProjectiveCohomology.coordinateProjMap_eq_projModelMap]
    exact Stacks.ProjectiveCohomology.projModelMap_comp_projModelMap_fromULiftInt R S _ h
  let G := (Grassmannian.pluckerMap.{u} 4 7).ker
  exact (Scheme.IdealSheafData.comap_comp G (changePlane h) (orderedProjection R)).symm.trans
    (congrArg (fun f => G.comap f) eq)

theorem row_comap (h : R →+* S) (a : LinearForm R) (b : LinearForm S)
    (eqn : MvPolynomial.map h a.val = b.val) :
    (rowIdeal a).comap (changePlane h) = rowIdeal b := by
  let f := changePlane h
  let L : (AmbientPlane R).Modules := twistingSheaf (polyGrading R orderedDimension) 1
  let M : (AmbientPlane S).Modules := twistingSheaf (polyGrading S orderedDimension) 1
  let e : (Scheme.Modules.pullback f).obj L ≅ M := projModelTwistTransport orderedDimension h 1
  let z := degreeSection (polyGrading R orderedDimension) 1 a
  letI : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback f).obj L) :=
    isInvertible_pullbackObj f L
  have transport : e.hom.app ⊤ (pullbackGlobalSections f L z) =
      degreeSection (polyGrading S orderedDimension) 1 b := by
    refine (congrArg (fun w : Γ((Scheme.Modules.pullback f).obj L,⊤) => e.hom.app ⊤ w)
      (pullbackGlobalSections_eq_pullbackSectionTop f L z)).trans ?_
    exact (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection
      orderedDimension h 1 a).trans
      (congrArg (degreeSection (polyGrading S orderedDimension) 1) (Subtype.ext eqn))
  exact (Stacks.Divisors.zeroScheme_pullback f L z).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f L z)).symm.trans
      (congrArg (fun w : Γ(M,⊤) => zeroScheme (AmbientPlane S) M w) transport))

theorem map_contraction (h : R →+* S) (B : Form R) (c : Fin 7) :
    MvPolynomial.map h (familyContraction B c).val = (familyContraction (B.map h) c).val := by
  unfold familyContraction
  rw [Submodule.coe_sum,Submodule.coe_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  by_cases t : a 0 < a 1 ∧ a 2 = c
  · simp only [if_pos t,Submodule.coe_smul,smul_eq_C_mul,map_mul,MvPolynomial.map_C,
      MvPolynomial.map_X,Matrix.map_apply]
  · simp only [if_neg t,Submodule.coe_zero,map_zero]

/-- Coordinatewise specialization commutes with the full ordered Plücker
ideal and all twenty-one contractions, scheme-theoretically. -/
theorem ideal_comap (h : R →+* S) (B : Net R) :
    (familyIdeal B).comap (changePlane h) = familyIdeal (mapNet h B) := by
  rw [familyIdeal,Scheme.IdealSheafData.comap_sup,ambient_comap,
    Claude20261209.GenusEight.Ring.comap_iSup,familyIdeal]
  congr 1
  apply congrArg iSup
  funext i
  exact row_comap h _ _ (map_contraction h (B i.1) i.2)

theorem plane_pullback (h : R →+* S) :
    IsPullback (changePlane h) (projToSpecCoeff S orderedDimension)
      (projToSpecCoeff R orderedDimension) (changeBase h) := by
  rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
    Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
  exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec R S orderedDimension h).flip

/-- Comparison directly with a supplied model, retaining the Plücker line. -/
theorem fibre (B : Net R) (h : R →+* S) {Y : Scheme.{u}}
    (j : Y ⟶ AmbientPlane S) [IsClosedImmersion j]
    (ker : j.ker = familyIdeal (mapNet h B)) :
    ∃ g : Y ⟶ total B, IsPullback g (j ≫ projToSpecCoeff S orderedDimension)
        (project B) (changeBase h) ∧
      Nonempty ((Scheme.Modules.pullback g).obj (line B) ≅
        (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading S orderedDimension) 1)) := by
  have eq : (embed B).ker.comap (changePlane h) = j.ker := by
    rw [embed,Scheme.IdealSheafData.ker_subschemeι,ideal_comap,ker]
  have le : (embed B).ker ≤ (j ≫ changePlane h).ker := by
    rw [Scheme.Hom.ker_comp]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr eq.le
  let g := IsClosedImmersion.lift (embed B) (j ≫ changePlane h) le
  have comm : g ≫ embed B = j ≫ changePlane h := IsClosedImmersion.lift_fac _ _ _
  have sq := isPullback_of_isClosedImmersion j (embed B) g (changePlane h) comm.symm eq
  refine ⟨g,sq.flip.paste_vert (plane_pullback h),?_⟩
  let H := twistingSheaf (polyGrading R orderedDimension) 1
  exact ⟨(Scheme.Modules.pullbackComp g (embed B)).app H ≪≫
    (Scheme.Modules.pullbackCongr comm).app H ≪≫
    ((Scheme.Modules.pullbackComp j (changePlane h)).app H).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (projModelTwistTransport orderedDimension h 1)⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Family
