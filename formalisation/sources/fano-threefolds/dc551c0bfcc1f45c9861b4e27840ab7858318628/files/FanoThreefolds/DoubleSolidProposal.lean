import FanoThreefolds.QuadricsProposal
import MMP.AlgebraicGeometry.Singularities.CyclicCover.Basic
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.SymmetricToLaurentIso
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.FermatQuartic.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceTwistCohomology

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection twistTensorIsoTwist)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance solidMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable abbrev DoubleSolidBase (k : Type u) [Field k] := AlgebraicGeometry.Proj (polyGrading k 3)

noncomputable abbrev doubleSolidTwist (k : Type u) [Field k] (n : ℤ) :
    (DoubleSolidBase k).Modules := twistingSheaf (polyGrading k 3) n

theorem doubleSolidTwistInvertible (k : Type u) [Field k] (n : ℤ) :
    Stacks.Ample.IsInvertibleModule (DoubleSolidBase k) (doubleSolidTwist k n) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 3) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3) n

attribute [local instance] doubleSolidTwistInvertible

theorem doubleSolidCyclicLineInvertible (k : Type u) [Field k] :
    AlgebraicGeometry.SheafOfModules.IsInvertible (DoubleSolidBase k).sheaf.obj
      (DoubleSolidBase k).ringCatSheaf.property (doubleSolidTwist k (-2)) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k (-2))

attribute [local instance] doubleSolidCyclicLineInvertible

noncomputable abbrev doubleSolidLineSituation (k : Type u) [Field k] :=
  MMP.Mori.cyclicCoverSituation (X := DoubleSolidBase k) (doubleSolidTwist k (-2))

/-- The fourth-degree equation is used as a section of the actual Serre twist. -/
noncomputable def doubleSolidQuarticIdeal {k : Type u} [Field k] (F : polyGrading k 3 4) :
    (DoubleSolidBase k).IdealSheafData :=
  zeroScheme (DoubleSolidBase k) (doubleSolidTwist k 4) (degreeSection (polyGrading k 3) 4 F)

/-- The two odd factors have total twist minus four, dual to the quartic twist. -/
noncomputable def doubleSolidSquareDualIso (k : Type u) [Field k] :
    (doubleSolidLineSituation k).symmetricAlgebra.piece (2 : ℤ) ≅
      Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (doubleSolidTwist k 4) := by
  let P := DoubleSolidBase k
  let A := polyGrading k 3
  let T := doubleSolidTwist k
  let hgen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k
  let e : T 4 ⊗ T (-4) ≅ 𝟙_ P.Modules :=
    twistTensorIsoTwist A hgen 4 (-4) 0 (by decide) ≪≫
      Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit A
  exact (doubleSolidLineSituation k).symmetricPieceIsoTensorPower 2 ≪≫
    twistTensorIsoTwist A hgen (-2) (-2) (-4) (by decide) ≪≫
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf P.presheaf P.ringCatSheaf.2
      (T 4) (T (-4)) e

noncomputable def doubleSolidQuarticPairing {k : Type u} [Field k] (F : polyGrading k 3 4) :
    (doubleSolidLineSituation k).symmetricAlgebra.piece (2 : ℤ) ⟶
      _root_.SheafOfModules.unit (DoubleSolidBase k).ringCatSheaf :=
  (doubleSolidSquareDualIso k).hom ≫
    dualEvalHom (doubleSolidTwist k 4) (degreeSection (polyGrading k 3) 4 F)

noncomputable abbrev QuarticDoubleCover {k : Type u} [Field k] (F : polyGrading k 3 4) : Scheme.{u} :=
  MMP.Mori.cyclicCover (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F)

noncomputable abbrev quarticDoubleProjection {k : Type u} [Field k] (F : polyGrading k 3 4) :
    QuarticDoubleCover F ⟶ DoubleSolidBase k :=
  MMP.Mori.cyclicCoverToBase (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F)

noncomputable def doubleSolidOddProduct {k : Type u} [Field k] (F : polyGrading k 3 4)
    (U : (DoubleSolidBase k).Opens) (x y : Γ(doubleSolidTwist k (-2), U)) : Γ(DoubleSolidBase k, U) :=
  let D := doubleSolidLineSituation k
  let e := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op U)
  (doubleSolidQuarticPairing F).val.app (op U) (((D.symmetricAlgebra.mul 1 1).app (op U)) (e x) (e y))

/-- A section of the direct image of the structure sheaf, written as a function on the preimage. -/
noncomputable def oddFunction {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ DoubleSolidBase k)
    (i : doubleSolidTwist k (-2) ⟶ (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf))
    (U : (DoubleSolidBase k).Opens) (x : Γ(doubleSolidTwist k (-2), U)) :
    X.presheaf.obj (op (π ⁻¹ᵁ U)) := i.val.app (op U) x

/-- The pushforward algebra has its given unit, an odd line summand and multiplication
of two odd sections prescribed by the quartic on every open of projective space. -/
def HasQuarticPushforwardAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (F : polyGrading k 3 4) : Prop :=
  ∃ i : doubleSolidTwist k (-2) ⟶ (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf),
    (∀ U : (DoubleSolidBase k).Opens, Function.Bijective
      (fun a : Γ(DoubleSolidBase k, U) × Γ(doubleSolidTwist k (-2), U) =>
        π.app U a.1 + oddFunction π i U a.2)) ∧
    ∀ (U : (DoubleSolidBase k).Opens) (x y : Γ(doubleSolidTwist k (-2), U)),
      oddFunction π i U x * oddFunction π i U y = π.app U (doubleSolidOddProduct F U x y)

def IsSmoothQuarticBranch {k : Type u} [Field k] (F : polyGrading k 3 4) : Prop :=
  Smooth ((doubleSolidQuarticIdeal F).subschemeι ≫ projToSpecCoeff k 3)

/-- The branch ideal from the odd multiplication agrees with the ordinary quartic ideal sheaf. -/
def QuarticBranchIdealAgreement {k : Type u} [Field k] (F : polyGrading k 3 4) : Prop :=
  MMP.Mori.zeroSchemeIdeal (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F) =
    doubleSolidQuarticIdeal F

def HasCompleteDoubleSolidMap {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) (π : X ⟶ DoubleSolidBase k) : Prop :=
  π ≫ projToSpecCoeff k 3 = s ∧ Nonempty ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 1) ≅ H) ∧
    Function.Bijective (pullbackSectionTop π (doubleSolidTwist k 1)) ∧
    IsFinite π ∧ Flat π ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2

def IntrinsicQuarticDoubleSolidStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 2 →
    Module.finrank k (globalSectionsOverField k s H) = 4 ∧
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) ∧
    ∃ π : X ⟶ DoubleSolidBase k, HasCompleteDoubleSolidMap s H π ∧
    ∃ F : polyGrading k 3 4, F.val ≠ 0 ∧ IsSmoothQuarticBranch F ∧ QuarticBranchIdealAgreement F ∧
      HasQuarticPushforwardAlgebra π F ∧ ∃ e : X ≅ QuarticDoubleCover F, e.hom ≫ quarticDoubleProjection F = π

def QuarticDoubleSolidInvariants {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) : Prop :=
  let s := π ≫ projToSpecCoeff k 3
  let T := fun n : ℤ => (Scheme.Modules.pullback π).obj (doubleSolidTwist k n)
  let H := T 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule X H) (_hw : Stacks.Ample.IsInvertibleModule X w)
      (_hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ T (-2)) ∧ Nonempty (A ≅ H ⊗ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 2 ∧ selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 16 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧ MMP.Mori.picardNumber s = 1 ∧
        Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X H h 2) ∧
        ∀ r : ℤ, 0 < r → ∀ (L : X.Modules) (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
          Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X L i r) → r ≤ 2

def SmoothQuarticDoubleSolidStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (F : polyGrading k 3 4),
    F.val ≠ 0 → IsSmoothQuarticBranch F →
    let π := quarticDoubleProjection F
    IsFinite π ∧ Flat π ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 ∧
    QuarticBranchIdealAgreement F ∧ HasQuarticPushforwardAlgebra π F ∧ QuarticDoubleSolidInvariants π

def FermatQuarticDoubleSolidExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    let F := AlgebraicGeometry.FermatQuartic.fermatPolynomial k
    F.val ≠ 0 ∧ IsSmoothQuarticBranch F ∧ Nonempty (doubleSolidQuarticIdeal F).subscheme ∧
      Nonempty (QuarticDoubleCover F)

end FanoThreefolds
