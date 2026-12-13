import FanoThreefolds.ClaudeGenusEightExistenceTarget
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.DegreeSectionBaseChange
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits

/-! Ring-level versions of the frozen Plücker and hyperplane ideal sheaves, and their
behaviour under coefficient base change. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

namespace FanoThreefolds.PanelE.Claude20261209.GenusEight.Ring
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

/-- The frozen form ideal, over an arbitrary coefficient ring. -/
def formIdeal (R : Type u) [CommRing R] (d : ℕ) (F : polyGrading R 14 d) :
    (AlgebraicGeometry.Proj (polyGrading R 14)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading R 14) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 14) (d : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading R 14) (d : ℤ)) (degreeSection (polyGrading R 14) d F)

theorem formIdeal_field (k : Type u) [Field k] (d : ℕ) (F : polyGrading k 14 d) :
    formIdeal k d F = API20261208.GenusEight.formIdeal k d F := rfl

/-- Coefficient change of a homogeneous form. -/
def mapForm {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S) {d : ℕ}
    (q : polyGrading R 14 d) : polyGrading S 14 d :=
  ⟨MvPolynomial.map h q.val, (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (((MvPolynomial.mem_homogeneousSubmodule _ _).1 q.property).map h)⟩

private theorem ringLine (R : Type u) [CommRing R] (d : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading R 14))
      (twistingSheaf (polyGrading R 14) d) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 14) d
attribute [local instance] ringLine

/-- Scheme-theoretic vanishing of a form commutes with coefficient change. -/
theorem comap_formIdeal {R T : Type u} [CommRing R] [CommRing T] (h : R →+* T) {d : ℕ}
    (a : polyGrading R 14 d) (b : polyGrading T 14 d) (eqn : MvPolynomial.map h a.val = b.val) :
    (formIdeal R d a).comap (projModelMap 14 h) = formIdeal T d b := by
  let f := projModelMap 14 h
  let L : (AlgebraicGeometry.Proj (polyGrading R 14)).Modules := twistingSheaf (polyGrading R 14) (d : ℤ)
  let T' : (AlgebraicGeometry.Proj (polyGrading T 14)).Modules := twistingSheaf (polyGrading T 14) (d : ℤ)
  let e : (Scheme.Modules.pullback f).obj L ≅ T' := projModelTwistTransport 14 h d
  let z := degreeSection (polyGrading R 14) d a
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading T 14))
      ((Scheme.Modules.pullback f).obj L) :=
    isInvertible_pullbackObj f L
  have transport : e.hom.app ⊤ (pullbackGlobalSections f L z) = degreeSection (polyGrading T 14) d b := by
    refine (congrArg (fun w : Γ((Scheme.Modules.pullback f).obj L,⊤) => e.hom.app ⊤ w)
      (pullbackGlobalSections_eq_pullbackSectionTop f L z)).trans ?_
    exact (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection 14 h d a).trans
      (congrArg (degreeSection (polyGrading T 14) d) (Subtype.ext eqn))
  exact (Stacks.Divisors.zeroScheme_pullback f L z).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f L z)).symm.trans
      (congrArg (fun w : Γ(T', ⊤) => zeroScheme (AlgebraicGeometry.Proj (polyGrading T 14)) T' w)
        transport))

theorem comap_iSup {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Sort*} (I : ι → Y.IdealSheafData) :
    (⨆ i, I i).comap f = ⨆ i, (I i).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight.Ring
