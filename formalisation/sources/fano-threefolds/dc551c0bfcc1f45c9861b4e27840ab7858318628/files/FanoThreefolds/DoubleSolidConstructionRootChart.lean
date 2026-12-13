import FanoThreefolds.DoubleSolidPullbackTwists
import FanoThreefolds.DoubleCoverAlgebraCore
import FanoThreefolds.CubicAdjunction
import StacksFrontier.AlgebraicGeometry.SymmetricPullback.Iso
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio
import FanoThreefolds.RecognitionEmbedding
import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.PolynomialModel
import FanoThreefolds.DoubleCoverAlgebraCharts

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistTensorIsoTwist)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidCyclicLineInvertible

namespace FanoThreefolds

@[instance_reducible] private noncomputable local instance auxiliarySolidMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] doubleSolidPullTwist_invertible

variable {k : Type u} [Field k] (F : polyGrading k 3 4)

theorem doubleSolidAuxiliaryBaseLine_invertible (k : Type u) [Field k] :
    AlgebraicGeometry.SheafOfModules.IsInvertible (DoubleSolidBase k).sheaf.obj
      (DoubleSolidBase k).ringCatSheaf.property (doubleSolidTwist k (-1)) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k (-1))

attribute [local instance] doubleSolidAuxiliaryBaseLine_invertible

theorem doubleSolidAuxiliaryLine_invertible :
    AlgebraicGeometry.SheafOfModules.IsInvertible (QuarticDoubleCover F).sheaf.obj
      (QuarticDoubleCover F).ringCatSheaf.property (doubleSolidPullTwist (quarticDoubleProjection F) (-1)) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidPullTwist_invertible _ _)

attribute [local instance] doubleSolidAuxiliaryLine_invertible

/-- Pullback of the graded pieces from the original projective space. The multiplication
in this comparison is pinned by the universal property of the symmetric algebra. -/
noncomputable def doubleSolidAuxiliaryPieceIso (n : ℤ) :
    (Scheme.Modules.pullback (quarticDoubleProjection F)).obj
      ((MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))).symmetricAlgebra.piece n) ≅
      (MMP.Mori.cyclicCoverSituation (doubleSolidPullTwist (quarticDoubleProjection F) (-1))).symmetricAlgebra.piece n :=
  Stacks.RingedSpace.pullbackSymmetricPieceIso (quarticDoubleProjection F).toLRSHom.toShHom
    (MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))).isSymmetricAlgebra_symmetricAlgebra
    (MMP.Mori.cyclicCoverSituation (doubleSolidPullTwist (quarticDoubleProjection F) (-1))).isSymmetricAlgebra_symmetricAlgebra n

noncomputable def doubleSolidAuxiliaryBaseSquareIso (k : Type u) [Field k] :
    (MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))).symmetricAlgebra.piece (2 : ℤ) ≅
      doubleSolidTwist k (-2) :=
  (MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))).symmetricPieceIsoTensorPower 2 ≪≫
    twistTensorIsoTwist (polyGrading k 3)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) (-1) (-1) (-2) (by decide)

/-- The odd coordinate of the first cover is the pairing for the second
quadratic cover: locally the new variable (t) satisfies (t^2=w). -/
noncomputable def doubleSolidAuxiliaryPairing :
    (MMP.Mori.cyclicCoverSituation (doubleSolidPullTwist (quarticDoubleProjection F) (-1))).symmetricAlgebra.piece
        (2 : ℤ) ⟶ _root_.SheafOfModules.unit (QuarticDoubleCover F).ringCatSheaf := by
  let π := quarticDoubleProjection F
  let N := doubleSolidPullTwist π (-1)
  let w : doubleSolidPullTwist π (-2) ⟶ _root_.SheafOfModules.unit (QuarticDoubleCover F).ringCatSheaf :=
    ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _).symm (quarticOddInclusion F)
  exact (doubleSolidAuxiliaryPieceIso F 2).inv ≫
    (Scheme.Modules.pullback π).map (doubleSolidAuxiliaryBaseSquareIso k).hom ≫ w

noncomputable abbrev DoubleSolidAuxiliaryCover :=
  MMP.Mori.cyclicCover (doubleSolidPullTwist (quarticDoubleProjection F) (-1)) 2 (doubleSolidAuxiliaryPairing F)

noncomputable abbrev doubleSolidAuxiliaryProjection : DoubleSolidAuxiliaryCover F ⟶ QuarticDoubleCover F :=
  MMP.Mori.cyclicCoverToBase (doubleSolidPullTwist (quarticDoubleProjection F) (-1)) 2 (doubleSolidAuxiliaryPairing F)

/-- The degree-one coordinate is normalized along the same graded pullback as its square. -/
noncomputable def doubleSolidAuxiliaryOddInclusion :
    doubleSolidPullTwist (quarticDoubleProjection F) (-1) ⟶
      (Scheme.Modules.pushforward (doubleSolidAuxiliaryProjection F)).obj
        (_root_.SheafOfModules.unit (DoubleSolidAuxiliaryCover F).ringCatSheaf) := by
  let π := quarticDoubleProjection F
  let N := doubleSolidPullTwist π (-1)
  let S := MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))
  exact (Scheme.Modules.pullback π).map (S.symmetricPieceIsoTensorPower 1).inv ≫
    (doubleSolidAuxiliaryPieceIso F 1).hom ≫
    ((MMP.Mori.cyclicCoverSituation N).symmetricPieceIsoTensorPower 1).hom ≫
    cyclicDoubleOddInclusion N (doubleSolidAuxiliaryPairing F)

/-- The auxiliary morphism is a genuine finite flat surjection over the given
cover, and its direct image is the structure module plus the inverse polarization. -/
theorem doubleSolid_auxiliary_projection :
    let q := doubleSolidAuxiliaryProjection F
    IsFinite q ∧ Flat q ∧ Surjective q ∧
    Nonempty ((Scheme.Modules.pushforward q).obj (_root_.SheafOfModules.unit (DoubleSolidAuxiliaryCover F).ringCatSheaf) ≅
      doubleCoverStructure (QuarticDoubleCover F) ⊞ doubleSolidPullTwist (quarticDoubleProjection F) (-1)) := by
  intro q
  let N := doubleSolidPullTwist (quarticDoubleProjection F) (-1)
  let σ := doubleSolidAuxiliaryPairing F
  exact ⟨MMP.Mori.isFinite_cyclicCoverToBase N 2 σ (by decide),
    MMP.Mori.flat_cyclicCoverToBase N 2 σ (by decide),
    MMP.Mori.surjective_cyclicCoverToBase N 2 σ (by decide), ⟨doubleCoverPushforwardIso N σ⟩⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.FundamentalGroup (dualSectionsHom pullbackDualSheafIso pullbackDualSheafIso_unit_apply)
open Stacks.ProjectiveFromSections
open Stacks.RingedSpace (pullbackUnit)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryBaseLine_invertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryLine_invertible
attribute [local instance] FanoThreefolds.doubleSolidPullTwist_invertible

namespace FanoThreefolds

@[instance_reducible] private noncomputable local instance solidFunctionalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A nonvanishing section of a line has a dual frame taking value one on it.
The frame freely generates the dual on the whole indicated open. -/
theorem doubleSolid_dualFrame {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (s : Γ(L, ⊤)) {U : X.Opens} (hU : U ≤ nvOpen L s) :
    ∃ b : Γ(dualSheaf L, U), evalAt L b (resT U s) = 1 ∧
      Function.Bijective (fun a : Γ(X,U) => a • b) := by
  let M := Stacks.NonvanishingSpelling.toSheafOfModules X L
  let σ := M.unitHomEquiv.symm ((Stacks.NonvanishingSpelling.sectionsEquiv X L).symm s)
  letI : IsIso (σ.over U) := Stacks.NonvanishingSpelling.isIso_over_of_le X L s hU
  let frame := Stacks.SheafOfModules.DualBasisOne.ofIsoUnit (asIso (σ.over U)).symm
  let b := dualBasisCoord L frame
  have hb : dualBasisSection L frame = resT U s := by
    change σ.val.app (op U) (1 : Γ(X,U)) = _
    let v : Γ(L,U) := resT U s
    letI : Module (Γ(X,U)) (Γ(L,U)) := (L.val.obj (op U)).isModule
    have one : (1 : Γ(X,U)) • v = v := one_smul (Γ(X,U)) v
    exact (Stacks.NonvanishingSpelling.unitHom_app X L s U 1).trans one
  have he := evalAt_dualBasisSection frame
  refine ⟨b, hb ▸ he, ?_, ?_⟩
  · intro a a' eq
    have h := congrArg (fun t : Γ(dualSheaf L, U) => evalAt L t (dualBasisSection L frame)) eq
    simpa only [evalAt_smul, show evalAt L b (dualBasisSection L frame) = 1 from he,
      smul_eq_mul, mul_one] using h
  · intro t
    exact ⟨_, smul_dualBasisCoord frame t⟩

/-- Local evaluation of the global dual section defined by a functional. -/
theorem doubleSolid_evalFunctional {X : Scheme.{u}} (M : X.Modules)
    (f : M ⟶ _root_.SheafOfModules.unit X.ringCatSheaf) (U : X.Opens) (v : Γ(M,U)) :
    evalAt M (resT U (dualSectionsHom M f)) v = f.val.app (op U) v := rfl

/-- Evaluation is unchanged by passage to the dual of the pullback, including
the map on coefficients. Both arguments are genuine pullback sections. -/
theorem doubleSolid_evalPullbackDual {X Y : Scheme.{u}} (f : X ⟶ Y)
    (N : Y.Modules) (hN : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} N)
    (U : Y.Opens) (a : Γ(dualSheaf N,U)) (v : Γ(N,U)) :
    evalAt ((Scheme.Modules.pullback f).obj N)
      ((pullbackDualSheafIso f N hN).hom.val.app (op (f ⁻¹ᵁ U))
        (pullbackUnit f.toLRSHom.toShHom (dualSheaf N) (op U) a))
      (pullbackUnit f.toLRSHom.toShHom N (op U) v) =
      f.app U (evalAt N a v) :=
  pullbackDualSheafIso_unit_apply f N hN U a v

noncomputable def doubleSolidBaseNegativeDualIso (k : Type u) [Field k] :
    doubleSolidTwist k (-1) ≅ dualSheaf (doubleSolidTwist k 1) := by
  let P := DoubleSolidBase k
  let T := doubleSolidTwist k
  let e : T 1 ⊗ T (-1) ≅ 𝟙_ P.Modules :=
    AlgebraicGeometry.ProjectiveSpectrum.Proj.twistTensorIsoTwist (polyGrading k 3)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) 1 (-1) 0 (by decide) ≪≫
      Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 3)
  exact Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf P.presheaf P.ringCatSheaf.2 _ _ e

/-- The positive twist as the dual of the negative twist, with the evaluation
pairing fixed by the displayed identification of the negative twist. -/
noncomputable def doubleSolidBasePositiveDualIso (k : Type u) [Field k] :
    doubleSolidTwist k 1 ≅ dualSheaf (doubleSolidTwist k (-1)) := by
  let H := doubleSolidTwist k 1
  let P := DoubleSolidBase k
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.2 H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).1 (doubleSolidTwistInvertible k 1)
  letI := isIso_toDoubleDual_of_isInvertible H
  exact asIso (toDoubleDual H) ≪≫ dualSheafIsoOfIso (doubleSolidBaseNegativeDualIso k)

set_option maxRecDepth 6000 in
theorem doubleSolidBasePositiveDualIso_eval (k : Type u) [Field k] (U : (DoubleSolidBase k).Opens)
    (s : Γ(doubleSolidTwist k 1,U)) (b : Γ(doubleSolidTwist k (-1),U)) :
    evalAt (doubleSolidTwist k (-1)) ((doubleSolidBasePositiveDualIso k).hom.val.app (op U) s) b =
      evalAt (doubleSolidTwist k 1) ((doubleSolidBaseNegativeDualIso k).hom.val.app (op U) b) s := by
  let H := doubleSolidTwist k 1
  let e := doubleSolidBaseNegativeDualIso k
  let t : Γ(dualSheaf (dualSheaf H), U) := (toDoubleDual H).val.app (op U) s
  exact (dualPairing_dualMap e.hom t (Over.mk (𝟙 U)) b).trans
    (toDoubleDual_val_app_apply H U s (e.hom.val.app (op U) b))

theorem doubleSolid_finiteFreeOfInvertible {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} L := by
  letI := Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule X L
  exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree L 1

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.FundamentalGroup (dualSectionsHom pullbackDualSheafIso)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidCyclicLineInvertible FanoThreefolds.doubleSolidAuxiliaryLine_invertible
attribute [local instance] FanoThreefolds.doubleSolidPullTwist_invertible

namespace FanoThreefolds

@[instance_reducible] private noncomputable local instance doubleSolidCoordinatesMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] (F : polyGrading k 3 4)

noncomputable abbrev doubleSolidAuxiliaryBaseMap : DoubleSolidAuxiliaryCover F ⟶ DoubleSolidBase k :=
  doubleSolidAuxiliaryProjection F ≫ quarticDoubleProjection F

noncomputable abbrev doubleSolidAuxiliaryTwist (n : ℤ) :=
  (Scheme.Modules.pullback (doubleSolidAuxiliaryProjection F)).obj
    (doubleSolidPullTwist (quarticDoubleProjection F) n)

theorem doubleSolidAuxiliaryTwist_invertible (n : ℤ) :
    Stacks.Ample.IsInvertibleModule (DoubleSolidAuxiliaryCover F) (doubleSolidAuxiliaryTwist F n) :=
  isInvertible_pullbackObj _ _

attribute [local instance] doubleSolidAuxiliaryTwist_invertible

/-- The duality on the auxiliary cover is pulled back twice from the original
base. This fixes the scale of the fifth coordinate relative to the other four. -/
noncomputable def doubleSolidAuxiliaryPolarDual :
    doubleSolidAuxiliaryTwist F 1 ≅ dualSheaf (doubleSolidAuxiliaryTwist F (-1)) := by
  let q := doubleSolidAuxiliaryProjection F
  let π := quarticDoubleProjection F
  let N := doubleSolidTwist k (-1)
  let a := (Scheme.Modules.pullback π).mapIso (doubleSolidBasePositiveDualIso k) ≪≫
    pullbackDualSheafIso π N (doubleSolid_finiteFreeOfInvertible N)
  exact (Scheme.Modules.pullback q).mapIso a ≪≫
    pullbackDualSheafIso q (doubleSolidPullTwist π (-1)) (doubleSolid_finiteFreeOfInvertible _)

/-- The new odd coordinate, as a functional on the pullback of the negative
hyperplane twist of the original projective three-space. -/
noncomputable def doubleSolidAuxiliaryRootFunctional :
    doubleSolidAuxiliaryTwist F (-1) ⟶
      _root_.SheafOfModules.unit (DoubleSolidAuxiliaryCover F).ringCatSheaf := by
  let q := doubleSolidAuxiliaryProjection F
  exact ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).symm (doubleSolidAuxiliaryOddInclusion F)

/-- The same root is a global section of the positive hyperplane twist. -/
noncomputable def doubleSolidAuxiliaryRootSection :
    Γ(doubleSolidAuxiliaryTwist F 1, ⊤) :=
  (doubleSolidAuxiliaryPolarDual F).inv.val.app (op ⊤)
    (dualSectionsHom (doubleSolidAuxiliaryTwist F (-1)) (doubleSolidAuxiliaryRootFunctional F))

noncomputable def doubleSolidBaseCoord (i : Fin 4) : Γ(doubleSolidTwist k 1, ⊤) :=
  degreeSection (polyGrading k 3) 1 ⟨MvPolynomial.X i, X_mem_one k 3 i⟩

noncomputable def doubleSolidAuxiliaryCoordinates :
    Fin 5 → Γ(doubleSolidAuxiliaryTwist F 1, ⊤) :=
  Fin.lastCases (doubleSolidAuxiliaryRootSection F) (fun i =>
    pullbackGlobalSections (doubleSolidAuxiliaryProjection F) _
      (pullbackGlobalSections (quarticDoubleProjection F) _ (doubleSolidBaseCoord i)))

/-- The affine opens for the first four coordinates are exactly the inverse images of the
four standard affine opens on the original projective space. -/
theorem doubleSolidAuxiliary_coordinate_open (i : Fin 4) :
    nvCover (doubleSolidAuxiliaryCoordinates F) i.castSucc =
      doubleSolidAuxiliaryBaseMap F ⁻¹ᵁ Proj.basicOpen (polyGrading k 3) (MvPolynomial.X i) := by
  let π := quarticDoubleProjection F
  let q := doubleSolidAuxiliaryProjection F
  have ambient := Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
    (polyGrading k 3) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k)
    Nat.one_pos 1 ⟨MvPolynomial.X i, X_mem_one k 3 i⟩
  have pre := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    π (doubleSolidTwist k 1) (doubleSolidBaseCoord i)
  have pre' := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    q (doubleSolidPullTwist π 1) (pullbackGlobalSections π _ (doubleSolidBaseCoord i))
  apply SetLike.coe_injective
  simp only [nvCover, nvOpen, doubleSolidAuxiliaryCoordinates, Fin.lastCases_castSucc]
  exact pre'.symm.trans (congrArg (fun S => q.base ⁻¹' S)
    (pre.symm.trans (congrArg (fun S => π.base ⁻¹' S) ambient)))

theorem doubleSolidAuxiliary_coordinates_generate : GeneratesStalks (doubleSolidAuxiliaryCoordinates F) := by
  apply Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem
  intro y
  have cover := Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 3
  obtain ⟨i, hy⟩ := Opens.mem_iSup.mp
    (show doubleSolidAuxiliaryBaseMap F y ∈ ⨆ i : Fin 4, Proj.basicOpen (polyGrading k 3)
      (MvPolynomial.X i) from cover.symm ▸ Opens.mem_top _)
  exact ⟨i.castSucc, (doubleSolidAuxiliary_coordinate_open F i).symm ▸ hy⟩

/-- The morphism defined by the four projective coordinates and the actual odd root,
in the ordinary polynomial model of projective four-space. -/
noncomputable def doubleSolidAuxiliaryProjectiveMap :
    DoubleSolidAuxiliaryCover F ⟶ Proj (polyGrading k 4) :=
  toPolynomialModel (doubleSolidAuxiliaryCoordinates F) (doubleSolidAuxiliary_coordinates_generate F)
    (doubleSolidAuxiliaryBaseMap F ≫ projToSpecCoeff k 3)

theorem doubleSolidAuxiliaryProjectiveMap_over :
    doubleSolidAuxiliaryProjectiveMap F ≫ projToSpecCoeff k 4 =
      doubleSolidAuxiliaryBaseMap F ≫ projToSpecCoeff k 3 :=
  toPolynomialModel_comp_projToSpecCoeff _ _ _

/-- The hyperplane sheaf of the ordinary projective target pulls back to the
fixed actual polarization pulled back from three-space. -/
theorem doubleSolidAuxiliaryProjectiveMap_hyperplane :
    Nonempty (restrictedTwist (doubleSolidAuxiliaryProjectiveMap F) 1 ≅
      doubleSolidPullTwist (doubleSolidAuxiliaryBaseMap F) 1) := by
  let S := Spec (.of k)
  let s := doubleSolidAuxiliaryBaseMap F ≫ projToSpecCoeff k 3
  let v := doubleSolidAuxiliaryCoordinates F
  let hs := doubleSolidAuxiliary_coordinates_generate F
  let φ := toProjectiveSpaceOver v hs s
  let m := (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k 4).iso
  let j := doubleSolidAuxiliaryProjectiveMap F
  obtain ⟨e, _⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver v hs s
  let T := Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf 4 S
  let cmp : (Scheme.Modules.pullback m.inv).obj T ≅
      AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 4) 1 :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 4)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 4 1
  have fac : j ≫ m.inv = φ := by change (φ ≫ m.hom) ≫ m.inv = φ; simp
  exact ⟨(Scheme.Modules.pullback j).mapIso cmp.symm ≪≫
    (Scheme.Modules.pullbackComp j m.inv).app _ ≪≫ (Scheme.Modules.pullbackCongr fac).app _ ≪≫ e ≪≫
    (Scheme.Modules.pullbackComp (doubleSolidAuxiliaryProjection F) (quarticDoubleProjection F)).app _⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.RingedSpace (pullbackUnit pullbackUnit_naturality)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidCyclicLineInvertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryLine_invertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryBaseLine_invertible

namespace FanoThreefolds

private theorem solidIso_inv_hom_app {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (s : M.val.obj (op U)) :
    e.inv.val.app (op U) (e.hom.val.app (op U) s) = s :=
  congrArg (fun f : M ⟶ M => f.val.app (op U) s) e.hom_inv_id

private theorem solidTranspose_app {X Y : Scheme.{u}} (g : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N) (U : Y.Opens) (x : M.val.obj (op U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm a).val.app (op (g ⁻¹ᵁ U))
      (pullbackUnit g.toLRSHom.toShHom M (op U) x) = a.val.app (op U) x := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  have h : adj.unit.app M ≫ (Scheme.Modules.pushforward g).map ((adj.homEquiv _ _).symm a) = a :=
    (adj.homEquiv_unit M N _).symm.trans ((adj.homEquiv _ _).apply_symm_apply a)
  exact congrArg (fun m : M ⟶ (Scheme.Modules.pushforward g).obj N => m.val.app (op U) x) h

noncomputable abbrev doubleSolidAuxiliaryBaseSym (k : Type u) [Field k] :=
  (MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))).symmetricAlgebra

variable {k : Type u} [Field k] (F : polyGrading k 3 4)

/-- A local linear element of the base odd line gives a function on the entire
preimage of the chart in the tower. -/
noncomputable def doubleSolidAuxiliaryChartRoot (U : (DoubleSolidBase k).Opens)
    (z : Γ((doubleSolidAuxiliaryBaseSym k).piece 1, U)) :
    Γ(DoubleSolidAuxiliaryCover F, doubleSolidAuxiliaryBaseMap F ⁻¹ᵁ U) := by
  let π := quarticDoubleProjection F
  let N := doubleSolidPullTwist π (-1)
  let V := π ⁻¹ᵁ U
  let B := MMP.Mori.cyclicCoverSituation N
  let u := pullbackUnit π.toLRSHom.toShHom ((doubleSolidAuxiliaryBaseSym k).piece 1) (op U) z
  let w := (doubleSolidAuxiliaryPieceIso F 1).hom.val.app (op V) u
  exact (cyclicDoubleOddInclusion N (doubleSolidAuxiliaryPairing F)).val.app (op V)
    ((B.symmetricPieceIsoTensorPower 1).hom.val.app (op V) w)

/-- Multiplication of the two new odd generators recovers precisely an original
odd generator, with its coefficient coming from the base chart. -/
theorem doubleSolidAuxiliaryChartRoot_mul (U : (DoubleSolidBase k).Opens)
    (z t : Γ((doubleSolidAuxiliaryBaseSym k).piece 1, U)) :
    doubleSolidAuxiliaryChartRoot F U z * doubleSolidAuxiliaryChartRoot F U t =
      (doubleSolidAuxiliaryProjection F).app (quarticDoubleProjection F ⁻¹ᵁ U)
        (oddFunction (quarticDoubleProjection F) (quarticOddInclusion F) U
          ((doubleSolidAuxiliaryBaseSquareIso k).hom.val.app (op U)
            (((doubleSolidAuxiliaryBaseSym k).mul 1 1).app (op U) z t))) := by
  let π := quarticDoubleProjection F
  let f := π.toLRSHom.toShHom
  let N := doubleSolidPullTwist π (-1)
  let S := MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))
  let B := MMP.Mori.cyclicCoverSituation N
  let V := π ⁻¹ᵁ U
  let iso₁ := doubleSolidAuxiliaryPieceIso F 1
  let iso₂ := doubleSolidAuxiliaryPieceIso F 2
  let bz := pullbackUnit f (S.symmetricAlgebra.piece 1) (op U) z
  let bt := pullbackUnit f (S.symmetricAlgebra.piece 1) (op U) t
  let c := B.symmetricPieceIsoTensorPower 1
  let z' := iso₁.hom.val.app (op V) bz
  let t' := iso₁.hom.val.app (op V) bt
  let σ := doubleSolidAuxiliaryPairing F
  refine (cyclicDoubleOdd_mul N σ V (c.hom.val.app (op V) z') (c.hom.val.app (op V) t')).trans ?_
  apply congrArg ((doubleSolidAuxiliaryProjection F).app V)
  refine (congrArg (σ.val.app (op V)) (congrArg₂ (fun x y => (B.symmetricAlgebra.mul 1 1).app (op V) x y)
    (solidIso_inv_hom_app c V z') (solidIso_inv_hom_app c V t'))).trans ?_
  have mul := Stacks.RingedSpace.pullbackSymmetricPieceIso_mul f
    S.isSymmetricAlgebra_symmetricAlgebra B.isSymmetricAlgebra_symmetricAlgebra
    1 1 (op V) bz bt
  let a := (S.symmetricAlgebra.mul 1 1).app (op U) z t
  let v := pullbackUnit f (S.symmetricAlgebra.piece 2) (op U) a
  have product : (B.symmetricAlgebra.mul 1 1).app (op V) z' t' = iso₂.hom.val.app (op V) v :=
    mul.symm.trans (congrArg (iso₂.hom.val.app (op V))
      (Stacks.RingedSpace.pullbackGradedAlgebra_mul_pullbackUnit f S.symmetricAlgebra 1 1 U z t))
  refine (congrArg (σ.val.app (op V)) product).trans ?_
  let w := ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _).symm (quarticOddInclusion F)
  let m := ((Scheme.Modules.pullback π).map (doubleSolidAuxiliaryBaseSquareIso k).hom).val.app (op V)
  exact (congrArg (fun x => w.val.app (op V) (m x)) (solidIso_inv_hom_app iso₂ V v)).trans
    ((congrArg (w.val.app (op V)) (Scheme.Modules.unit_app_val_app_naturality π
      (doubleSolidAuxiliaryBaseSquareIso k).hom U a)).trans
      (solidTranspose_app π (quarticOddInclusion F) U _))

end FanoThreefolds

end

