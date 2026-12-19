import FanoThreefolds.LowGenusImageBound
import FanoThreefolds.LowGenusFormRestriction
import FanoThreefolds.LowGenusTargets
import FanoThreefolds.PanelBEmbeddingQuadrics

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)

/-- Product formula on the scheme-theoretic image, for a finite dominant factor
of the original polarized map and any of the three genera. -/
theorem imageDegree {N : ℕ} {d : ℤ} (v : AtVolume s hd d)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (c : CompletePolarization s j)
    [IsIntegral X] [IsIntegral j.ker.subscheme] (p : X ⟶ j.ker.subscheme) [IsFinite p] [IsDominant p]
    (factor : p ≫ j.ker.subschemeι = j) :
    let i := j.ker.subschemeι
    ∃ dy : topologicalKrullDim j.ker.subscheme = 3, (degreeOver p : ℤ) *
      selfIntersectionNumber k (i ≫ projToSpecCoeff k N) (𝟙 _) 3 dy.le (PanelG.RegularCut.cutTwist i 1) = d := by
  intro i
  let q := i ≫ projToSpecCoeff k N
  let L := PanelG.RegularCut.cutTwist i 1
  let T := twistingSheaf (polyGrading k N) 1
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s hd
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k N))
  letI : Stacks.Ample.IsInvertibleModule _ L := PanelG.RegularCut.cutTwistInvertible i 1
  obtain ⟨base,⟨pol⟩,_⟩ := c
  have tri : p ≫ q = s := (Category.assoc p i _).symm.trans ((congrArg (· ≫ projToSpecCoeff k N) factor).trans base)
  let e : (Scheme.Modules.pullback p).obj L ≅ A :=
    (Scheme.Modules.pullbackComp p i).app T ≪≫ (Scheme.Modules.pullbackCongr factor).app T ≪≫ pol
  have dy := (topologicalKrullDim_eq_of_isFinite_of_isDominant p).symm.trans hd
  have volume : selfIntersectionNumber k s (𝟙 X) 3 hd.le A = d := v.2.2.2
  exact ⟨dy,(anticanonicalImage_degree_product s hd q dy p tri L A e (Iso.refl A) v.1).trans
    ((anticanonicalVolume_eq_twice_sections_sub_six s hd A (Iso.refl A) v.1).symm.trans volume)⟩

/-- Six independent quadratic equations on the actual image in the putative
double-map branch for genus five. They vanish scheme-theoretically over k. -/
theorem genusFiveDoubleImage_sixEquations (v : AtVolume s hd 8)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (c : CompletePolarization s j)
    [IsIntegral X] [IsIntegral j.ker.subscheme] (p : X ⟶ j.ker.subscheme) [IsFinite p] [IsDominant p]
    (factor : p ≫ j.ker.subschemeι = j) (two : degreeOver p = 2) :
    ∃ F : Fin 6 → polyGrading k 6 2, LinearIndependent k F ∧
      ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ j.ker := by
  let i := j.ker.subschemeι
  let q := i ≫ projToSpecCoeff k 6
  let L := PanelG.RegularCut.cutTwist i 1
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k 6))
  letI : Stacks.Ample.IsInvertibleModule _ L := PanelG.RegularCut.cutTwistInvertible i 1
  obtain ⟨dy,deg⟩ := imageDegree s hd v j c p factor
  rw [two] at deg
  have volume : selfIntersectionNumber k q (𝟙 _) 3 dy.le L = 4 := by
    change (2 : ℤ) * selfIntersectionNumber k q (𝟙 _) 3 dy.le L = 8 at deg
    omega
  have ample := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 6)
  have bound := squareSections_le_four_cube_add_six q dy i rfl L
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i _ ample) (Iso.refl _)
  rw [volume] at bound
  let e := PanelB.polynomialPullbackTwistPower i L (Iso.refl _) 2
  have rank := (finrank_globalSectionsOverField k q _).trans
    ((finrank_cohomologyOverField_eq_of_iso k q e 0).trans (finrank_globalSectionsOverField k q _).symm)
  have ambient : Module.finrank k (polyGrading k 6 2) = 28 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 7) k 2) = 28
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  obtain ⟨F,hF,onF⟩ := existsIndependentEquations i 2 6 (by decide) (by
    change 6 + Module.finrank k (globalSectionsOverField k q (PanelG.RegularCut.cutTwist i (2 : ℤ))) ≤ _
    rw [ambient,rank]; omega)
  exact ⟨F,hF,fun a => (onF a).trans j.ker.ker_subschemeι.le⟩

end FanoThreefolds.PanelE.LowGenus
