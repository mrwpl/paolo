import FanoThreefolds.PanelEGenusTwoCoverAlgebraTarget

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistTensorIsoTwist)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance sexticMonoidal (P : Scheme.{u}) :
    MonoidalCategory P.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal P.sheaf.obj P.ringCatSheaf.property

/-- The odd summand on polynomial projective three-space. -/
noncomputable abbrev sexticLine (k : Type u) [Field k] := doubleSolidTwist k (-3)

theorem sexticLineInvertible (k : Type u) [Field k] :
    AlgebraicGeometry.SheafOfModules.IsInvertible (DoubleSolidBase k).sheaf.obj
      (DoubleSolidBase k).ringCatSheaf.property (sexticLine k) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k (-3))

attribute [local instance] doubleSolidTwistInvertible sexticLineInvertible

noncomputable abbrev sexticSituation (k : Type u) [Field k] :=
  MMP.Mori.cyclicCoverSituation (X := DoubleSolidBase k) (sexticLine k)

/-- The closed subscheme cut out by the original homogeneous polynomial. -/
noncomputable def sexticIdeal {k : Type u} [Field k] (F : polyGrading k 3 6) :
    (DoubleSolidBase k).IdealSheafData :=
  zeroScheme (DoubleSolidBase k) (doubleSolidTwist k 6) (degreeSection (polyGrading k 3) 6 F)

noncomputable def sexticSquareDualIso (k : Type u) [Field k] :
    (sexticSituation k).symmetricAlgebra.piece (2 : ℤ) ≅
      Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (doubleSolidTwist k 6) := by
  let P := DoubleSolidBase k
  let A := polyGrading k 3
  let T := doubleSolidTwist k
  let hgen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k
  let e : T 6 ⊗ T (-6) ≅ 𝟙_ P.Modules :=
    twistTensorIsoTwist A hgen 6 (-6) 0 (by decide) ≪≫
      Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit A
  exact (sexticSituation k).symmetricPieceIsoTensorPower 2 ≪≫
    twistTensorIsoTwist A hgen (-3) (-3) (-6) (by decide) ≪≫
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf P.presheaf P.ringCatSheaf.2
      (T 6) (T (-6)) e

noncomputable def sexticPairing {k : Type u} [Field k] (F : polyGrading k 3 6) :
    (sexticSituation k).symmetricAlgebra.piece (2 : ℤ) ⟶ doubleCoverStructure (DoubleSolidBase k) :=
  (sexticSquareDualIso k).hom ≫
    dualEvalHom (doubleSolidTwist k 6) (degreeSection (polyGrading k 3) 6 F)

noncomputable abbrev SexticDoubleCover {k : Type u} [Field k] (F : polyGrading k 3 6) : Scheme.{u} :=
  MMP.Mori.cyclicCover (sexticLine k) 2 (sexticPairing F)

noncomputable abbrev sexticDoubleProjection {k : Type u} [Field k] (F : polyGrading k 3 6) :
    SexticDoubleCover F ⟶ DoubleSolidBase k :=
  MMP.Mori.cyclicCoverToBase (sexticLine k) 2 (sexticPairing F)

noncomputable def sexticOddProduct {k : Type u} [Field k] (F : polyGrading k 3 6)
    (U : (DoubleSolidBase k).Opens) (x y : Γ(sexticLine k, U)) : Γ(DoubleSolidBase k, U) :=
  let D := sexticSituation k
  let e := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op U)
  (sexticPairing F).val.app (op U) (((D.symmetricAlgebra.mul 1 1).app (op U)) (e x) (e y))

/-- The original projection gives the even unit. The equation prescribes odd multiplication on every open. -/
def HasSexticPushforwardAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (F : polyGrading k 3 6) : Prop :=
  ∃ i : sexticLine k ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure X),
    (∀ U : (DoubleSolidBase k).Opens, Function.Bijective
      (fun a : Γ(DoubleSolidBase k, U) × Γ(sexticLine k, U) =>
        π.app U a.1 + doubleCoverSectionFunction π i U a.2)) ∧
    ∀ (U : (DoubleSolidBase k).Opens) (x y : Γ(sexticLine k, U)),
      doubleCoverSectionFunction π i U x * doubleCoverSectionFunction π i U y =
        π.app U (sexticOddProduct F U x y)

def IsSmoothSexticBranch {k : Type u} [Field k] (F : polyGrading k 3 6) : Prop :=
  Smooth ((sexticIdeal F).subschemeι ≫ projToSpecCoeff k 3)

def SexticBranchIdealAgreement {k : Type u} [Field k] (F : polyGrading k 3 6) : Prop :=
  MMP.Mori.zeroSchemeIdeal (sexticLine k) 2 (sexticPairing F) = sexticIdeal F

/-- Intrinsic recognition on the supplied smooth polarized threefold over the original field. -/
def GenusTwoRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI inv : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let c := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ l : X.picardGroup, X.picardClass A c = n • l} 1 →
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    Module.finrank k (globalSectionsOverField k s A) = 4 ∧
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) ∧
    ∃ π : X ⟶ DoubleSolidBase k, HasCompleteDoubleSolidMap s A π ∧
      ∃ F : polyGrading k 3 6, F.val ≠ 0 ∧ IsSmoothSexticBranch F ∧
        SexticBranchIdealAgreement F ∧ HasSexticPushforwardAlgebra π F ∧
          ∃ e : X ≅ SexticDoubleCover F, e.hom ≫ sexticDoubleProjection F = π

/-- Canonical bundle, polarization, integral intersection, integral Picard group and numerical rank. -/
def SexticDoubleSolidConclusion {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ DoubleSolidBase k) : Prop :=
  let s := π ≫ projToSpecCoeff k 3
  let T := fun n : ℤ => (Scheme.Modules.pullback π).obj (doubleSolidTwist k n)
  let H := T 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (dim : topologicalKrullDim X = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule X H)
      (_hw : Stacks.Ample.IsInvertibleModule X w) (hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ T (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 2 ∧
      selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧ MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup, X.picardClass A
          ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA) = r • c} 1

def GenusTwoConstructionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (F : polyGrading k 3 6),
    F.val ≠ 0 → IsSmoothSexticBranch F →
    let π := sexticDoubleProjection F
    IsFinite π ∧ Flat π ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 ∧
      SexticBranchIdealAgreement F ∧ HasSexticPushforwardAlgebra π F ∧ SexticDoubleSolidConclusion π

end FanoThreefolds.PanelE
