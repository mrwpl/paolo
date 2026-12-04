import FanoThreefolds.CubicFiberCoefficientNaturality
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.DegreeSectionBaseChange
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projToSpecCoeff_eq_projModelToSpec
  isPullback_projModelToSpec projModelTwistTransport)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section
variable (k K : Type u) [Field k] [Field K] [Algebra k K]

theorem ambient_map_cartesian : IsPullback (ambientScalarMap k K) (projToSpecCoeff K 4)
    (projToSpecCoeff k 4) (scalarStructure k K) := by
  have m : ambientScalarMap k K = projModelMap 4 (algebraMap k K) := rfl
  rw [m,projToSpecCoeff_eq_projModelToSpec,projToSpecCoeff_eq_projModelToSpec]
  exact (isPullback_projModelToSpec k K 4 (algebraMap k K)).flip

def ambientFiberMap (p : Spec (.of K) ⟶ coefficientProjectiveSpace k)
    (base : p ≫ coefficientStructure k = scalarStructure k K) :
    ambientProjectiveSpace K ⟶ productScheme k :=
  pullback.lift (ambientScalarMap k K) (projToSpecCoeff K 4 ≫ p) (by
    rw [Category.assoc,base]
    exact (ambient_map_cartesian k K).w)

@[reassoc] theorem ambientFiberMap_first {p : Spec (.of K) ⟶ coefficientProjectiveSpace k}
    (base : p ≫ coefficientStructure k = scalarStructure k K) :
    ambientFiberMap k K p base ≫ firstProjection k = ambientScalarMap k K :=
  pullback.lift_fst _ _ _

@[reassoc] theorem ambientFiberMap_second {p : Spec (.of K) ⟶ coefficientProjectiveSpace k}
    (base : p ≫ coefficientStructure k = scalarStructure k K) :
    ambientFiberMap k K p base ≫ secondProjection k = projToSpecCoeff K 4 ≫ p :=
  pullback.lift_snd _ _ _

theorem ambientFiberMap_cartesian {p : Spec (.of K) ⟶ coefficientProjectiveSpace k}
    (base : p ≫ coefficientStructure k = scalarStructure k K) :
    IsPullback (ambientFiberMap k K p base) (projToSpecCoeff K 4) (secondProjection k) p := by
  apply IsPullback.of_right _ (ambientFiberMap_second k K base)
    (IsPullback.of_hasPullback (projToSpecCoeff k 4) (coefficientStructure k))
  rw [ambientFiberMap_first,base]
  exact ambient_map_cartesian k K

private theorem subscheme_cartesian_of_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) (J : X.IdealSheafData) (eqn : I.comap f = J) :
    ∃ g : J.subscheme ⟶ I.subscheme, IsPullback g J.subschemeι I.subschemeι f := by
  subst J
  let g := Scheme.IdealSheafData.subschemeMap _ _ f (I.le_map_comap f)
  have orig : IsPullback (I.comap f).subschemeι g f I.subschemeι :=
    IsPullback.of_iso_pullback ⟨by simp [g]⟩ (I.comapIso f)
      (I.comapIso_hom_fst f) (I.comapIso_hom_snd f)
  exact ⟨g, orig.flip⟩

set_option maxHeartbeats 600000 in
/-- For the actual cubic and its coefficient point over any extension, the single
specialization of the ideal gives the Cartesian family fiber and the original
polynomial polarization with its two structure triangles. -/
theorem hasCubicFiber_of_specialization (F : polyGrading K 4 3) (a : CoefficientIndex)
    (ha : coefficientTuple K F a ≠ 0)
    (specializes : (universalIdeal k).comap
      (ambientFiberMap k K (parameterPoint k K F a ha) (parameterPoint_base F a ha)) = cubicIdeal K F) :
    HasCubicFiber k K F a ha := by
  let p := parameterPoint k K F a ha
  have base : p ≫ coefficientStructure k = scalarStructure k K := parameterPoint_base F a ha
  let f := ambientFiberMap k K p base
  let I := universalIdeal k
  let J := cubicIdeal K F
  let j := J.subschemeι
  have eqn : I.comap f = J := specializes
  obtain ⟨g, sq⟩ := subscheme_cartesian_of_comap I f J eqn
  have ambient := ambientFiberMap_cartesian k K base
  refine ⟨base,g,sq.paste_vert ambient,?_,?_⟩
  · rw [← Category.assoc,sq.w,Category.assoc,ambientFiberMap_first]
  · have w : g ≫ I.subschemeι ≫ firstProjection k = j ≫ ambientScalarMap k K := by
      rw [← Category.assoc,sq.w,Category.assoc,ambientFiberMap_first]
    let O := twistingSheaf (polyGrading k 4) (1 : ℤ)
    have pol : (Scheme.Modules.pullback (ambientScalarMap k K)).obj O ≅
        twistingSheaf (polyGrading K 4) (1 : ℤ) :=
      projModelTwistTransport 4 (algebraMap k K) 1
    refine ⟨(Scheme.Modules.pullbackComp g (I.subschemeι ≫ firstProjection k)).app O ≪≫
      (Scheme.Modules.pullbackCongr w).app O ≪≫
      ((Scheme.Modules.pullbackComp j (ambientScalarMap k K)).app O).symm ≪≫
      (Scheme.Modules.pullback j).mapIso pol⟩
end
end FanoThreefolds.PanelB.CubicFamily
