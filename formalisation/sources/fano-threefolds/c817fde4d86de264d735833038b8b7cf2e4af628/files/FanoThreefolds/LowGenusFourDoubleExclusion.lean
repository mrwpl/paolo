import FanoThreefolds.LowGenusCompleteSystem
import FanoThreefolds.LowGenusImageEquations
import FanoThreefolds.LowGenusFiveSpaceCuts
import FanoThreefolds.LowGenusPrimitiveEquations
import FanoThreefolds.LowGenusQuadricNet

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelG.RegularCut (equationIdeal)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- The degree-three integral image in projective five-space would carry a net
of quadrics. Its generic prime and the integral original hyperplane sections
make those three equations regular, contradicting its actual dimension. -/
theorem genusFour_not_doubleMap {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (v : AtVolume s dim 6) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5))
    (comp : CompletePolarization s j) : ¬ DoubleMapToImage j := by
  rintro ⟨intX,intY,p,fin,dom,fac,_,two⟩
  letI : IsIntegral X := intX
  letI : IsIntegral j.ker.subscheme := intY
  letI : IsFinite p := fin
  letI : IsDominant p := dom
  let i := j.ker.subschemeι
  let q := i ≫ projToSpecCoeff k 5
  let L := PanelG.RegularCut.cutTwist i 1
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k 5))
  letI : Stacks.Ample.IsInvertibleModule _ L := PanelG.RegularCut.cutTwistInvertible i 1
  obtain ⟨dy,mul⟩ := imageDegree s dim v j comp p fac
  rw [two] at mul
  have vol : selfIntersectionNumber k q (𝟙 _) 3 dy.le L = 3 := by
    change (2 : ℤ) * selfIntersectionNumber k q (𝟙 _) 3 dy.le L = 6 at mul
    omega
  have ample := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 5)
  have bound := squareSections_le_four_cube_add_six q dy i rfl L
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i _ ample) (Iso.refl _)
  rw [vol] at bound
  let e := PanelB.polynomialPullbackTwistPower i L (Iso.refl L) 2
  have rank : Module.finrank k (globalSectionsOverField k q (PanelG.RegularCut.cutTwist i (2 : ℤ))) =
      Module.finrank k (globalSectionsOverField k q (Stacks.Ample.tensorPowModule _ L (2 : ℤ))) :=
    (finrank_globalSectionsOverField k q _).trans
    ((finrank_cohomologyOverField_eq_of_iso k q e 0).trans (finrank_globalSectionsOverField k q _).symm)
  have rankNat : Module.finrank k (globalSectionsOverField k q (PanelG.RegularCut.cutTwist i ((2 : ℕ) : ℤ))) =
      Module.finrank k (globalSectionsOverField k q (Stacks.Ample.tensorPowModule _ L (2 : ℤ))) :=
    (congrArg (fun z : ℤ => Module.finrank k (globalSectionsOverField k q (PanelG.RegularCut.cutTwist i z)))
      (show ((2 : ℕ) : ℤ) = 2 by rfl)).trans rank
  have ambient : Module.finrank k (polyGrading k 5 2) = 21 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 6) k 2) = 21
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have small : Module.finrank k (globalSectionsOverField k q (Stacks.Ample.tensorPowModule _ L (2 : ℤ))) ≤ 18 := by
    omega
  obtain ⟨F,ind,onF⟩ := existsIndependentEquations i 2 3 (by decide)
    ((Nat.add_le_add_left (rankNat.le.trans small) 3).trans_eq ambient.symm)
  have vanishes (a : Fin 3) : equationIdeal (F a) ≤ j.ker := (onF a).trans j.ker.ker_subschemeι.le
  let η := j (genericPoint X)
  let P := η.asHomogeneousIdeal.toIdeal
  letI : P.IsPrime := η.isPrime
  have nz : (F 0).val ≠ 0 := fun h => ind.ne_zero 0 (Subtype.ext h)
  have high := completeMap_noTwoProducts s dim v j comp (F 0) nz (vanishes 0)
  have reg := QuadricNet.regularTriple_of_equations F ind P
    (fun a => mem_imagePrime_of_equation j 2 (F a) (vanishes a) (genericPoint X))
    (lowDegree_zero_of_mem_genericPrime j comp.2.2.1) high
  exact no_regular_triple_in_projective_five i dy (fun _ => 2) F reg onF

end FanoThreefolds.PanelE.LowGenus
