import FanoThreefolds.DoubleSolidProposal

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds.Audit

@[instance_reducible] noncomputable local instance solidAuditMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] doubleSolidTwistInvertible doubleSolidCyclicLineInvertible

private noncomputable abbrev branchIdeal {k : Type u} [Field k] (F : polyGrading k 3 4) :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 3) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3) (4 : ℤ)
  zeroScheme (AlgebraicGeometry.Proj (polyGrading k 3)) (twistingSheaf (polyGrading k 3) 4)
    (degreeSection (polyGrading k 3) 4 F)

private noncomputable def specifiedProjection {k : Type u} [Field k] (F : polyGrading k 3 4) :
    QuarticDoubleCover F ⟶ DoubleSolidBase k :=
  MMP.Mori.cyclicCoverToBase (doubleSolidTwist k (-2)) 2
    ((doubleSolidSquareDualIso k).hom ≫ dualEvalHom (X := AlgebraicGeometry.Proj (polyGrading k 3)) (twistingSheaf (polyGrading k 3) 4)
      (degreeSection (polyGrading k 3) 4 F))

def ExpandedQuarticPushforward {k : Type u} [Field k] {X : Scheme.{u}}
    (g : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) (F : polyGrading k 3 4) : Prop :=
  let P := AlgebraicGeometry.Proj (polyGrading k 3)
  let N := doubleSolidTwist k (-2)
  let D := MMP.Mori.cyclicCoverSituation (X := P) N
  ∃ odd : N ⟶ (Scheme.Modules.pushforward g).obj (_root_.SheafOfModules.unit X.ringCatSheaf),
    let ev (V : P.Opens) (x : Γ(N,V)) : X.presheaf.obj (op (g ⁻¹ᵁ V)) := odd.val.app (op V) x
    (∀ V : P.Opens, Function.Bijective
      (fun x : Γ(P,V) × Γ(N,V) => g.app V x.1 + ev V x.2)) ∧
    ∀ (V : P.Opens) (x y : Γ(N,V)),
      let fromLine := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op V)
      let prod := ((D.symmetricAlgebra.mul 1 1).app (op V)) (fromLine x) (fromLine y)
      ev V x * ev V y =
        g.app V ((dualEvalHom (X := AlgebraicGeometry.Proj (polyGrading k 3)) (twistingSheaf (polyGrading k 3) 4) (degreeSection (polyGrading k 3) 4 F)).val.app
          (op V) ((doubleSolidSquareDualIso k).hom.val.app (op V) prod))

def ExpandedIntrinsicQuarticDoubleSolid : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (.of k)) [IsProjectiveVariety k p] [Smooth p]
    (dim : topologicalKrullDim X = 3) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L],
    let LL : X.Modules := L ⊗ L
    Scheme.Modules.IsAmple X L →
    Nonempty (Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3) ≅ LL) →
    intersectionNumber k p (𝟙 X) 3 dim.le (fun _ : Fin 3 => L) = 2 →
    Module.finrank k (globalSectionsOverField k p L) = 4 ∧
    (∀ (x : X) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x),
      ∃ (T : Finset (Γ(L, ⊤))) (a : Γ(L, ⊤) → X.presheaf.stalk x),
        v = ∑ t ∈ T, a t • (L.presheaf.Γgerm x).hom t) ∧
    ∃ g : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3),
      (g ≫ projToSpecCoeff k 3 = p ∧
       Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading k 3) 1) ≅ L) ∧
       Function.Bijective (pullbackSectionTop g (twistingSheaf (polyGrading k 3) 1)) ∧
       IsFinite g ∧ Flat g ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank g 2) ∧
      ∃ F : polyGrading k 3 4, (F : MvPolynomial (Fin 4) k) ≠ 0 ∧
        Smooth ((branchIdeal F).subschemeι ≫ projToSpecCoeff k 3) ∧
        MMP.Mori.zeroSchemeIdeal (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F) = branchIdeal F ∧
        ExpandedQuarticPushforward g F ∧
        ∃ e : X ≅ MMP.Mori.cyclicCover (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F),
          e.hom ≫ specifiedProjection F = g

def ExpandedDoubleSolidInvariants {k : Type u} [Field k] {X : Scheme.{u}}
    (g : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) : Prop :=
    let p := g ≫ projToSpecCoeff k 3
    let L : X.Modules := (Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading k 3) 1)
    let LL : X.Modules := L ⊗ L
    let w : X.Modules := Scheme.Hom.relativeDifferentialForms p 3
    let A : X.Modules := Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2 w
    IsProjectiveVariety k p ∧ Smooth p ∧ IsIntegral X ∧
    ∃ (dim : topologicalKrullDim X = 3) (_ : IsProper p) (_ : Stacks.Ample.IsInvertibleModule X L)
      (_ : Stacks.Ample.IsInvertibleModule X w) (_ : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ (Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading k 3) (-2))) ∧
      Nonempty (A ≅ LL) ∧ Scheme.Modules.IsAmple X L ∧ Scheme.Modules.IsAmple X A ∧
      intersectionNumber k p (𝟙 X) 3 dim.le (fun _ : Fin 3 => L) = 2 ∧
      intersectionNumber k p (𝟙 X) 3 dim.le (fun _ : Fin 3 => A) = 16 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L,
        Function.Bijective (fun n : ℤ => n • X.picardClass L h) ∧ MMP.Mori.picardNumber p = 1 ∧
        Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X L h 2) ∧
        ∀ n : ℤ, 0 < n → ∀ (M : X.Modules) (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M),
          Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X M i n) → n ≤ 2

def ExpandedSmoothQuarticDoubleSolid : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (F : polyGrading k 3 4),
    (F : MvPolynomial (Fin 4) k) ≠ 0 → Smooth ((branchIdeal F).subschemeι ≫ projToSpecCoeff k 3) →
    let X := MMP.Mori.cyclicCover (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F)
    let g : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3) := specifiedProjection F
    IsFinite g ∧ Flat g ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank g 2 ∧
    MMP.Mori.zeroSchemeIdeal (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F) = branchIdeal F ∧
    ExpandedQuarticPushforward g F ∧ ExpandedDoubleSolidInvariants g

def ExpandedFermatQuarticDoubleSolidExistence : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    let F := AlgebraicGeometry.FermatQuartic.fermatPolynomial k
    (F : MvPolynomial (Fin 4) k) ≠ 0 ∧ Smooth ((branchIdeal F).subschemeι ≫ projToSpecCoeff k 3) ∧
    Nonempty (branchIdeal F).subscheme ∧ Nonempty (MMP.Mori.cyclicCover (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F))

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

example : IntrinsicQuarticDoubleSolidStatement.{u} = ExpandedIntrinsicQuarticDoubleSolid.{u} := rfl
example : SmoothQuarticDoubleSolidStatement.{u} = ExpandedSmoothQuarticDoubleSolid.{u} := rfl
example : FermatQuarticDoubleSolidExistenceStatement.{u} = ExpandedFermatQuarticDoubleSolidExistence.{u} := rfl

end FanoThreefolds.Audit

#print axioms FanoThreefolds.doubleSolidTwistInvertible
#print axioms FanoThreefolds.doubleSolidCyclicLineInvertible
#print axioms FanoThreefolds.doubleSolidSquareDualIso
#print axioms FanoThreefolds.doubleSolidQuarticPairing
#print axioms FanoThreefolds.doubleSolidOddProduct
#print axioms FanoThreefolds.HasQuarticPushforwardAlgebra
#print axioms FanoThreefolds.QuarticBranchIdealAgreement
#print axioms FanoThreefolds.HasCompleteDoubleSolidMap
#print axioms FanoThreefolds.QuarticDoubleSolidInvariants
#print axioms FanoThreefolds.IntrinsicQuarticDoubleSolidStatement
#print axioms FanoThreefolds.SmoothQuarticDoubleSolidStatement
#print axioms FanoThreefolds.FermatQuarticDoubleSolidExistenceStatement
#print axioms FanoThreefolds.Audit.ExpandedIntrinsicQuarticDoubleSolid
#print axioms FanoThreefolds.Audit.ExpandedSmoothQuarticDoubleSolid
#print axioms FanoThreefolds.Audit.ExpandedFermatQuarticDoubleSolidExistence
