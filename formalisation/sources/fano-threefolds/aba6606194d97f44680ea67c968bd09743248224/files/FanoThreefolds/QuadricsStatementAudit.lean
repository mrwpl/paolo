import FanoThreefolds.QuadricsProposal

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
namespace FanoThreefolds.Audit

@[instance_reducible] noncomputable local instance quadricsAuditMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The ambient ideal sum imposes both equations as sections of the actual O(2). -/
noncomputable def expandedQuadricsIdeal (k : Type u) [Field k] (F G : polyGrading k 5 2) :
    (AlgebraicGeometry.Proj (polyGrading k 5)).IdealSheafData :=
  let A := polyGrading k 5
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) (2 : ℤ)
  zeroScheme _ (twistingSheaf A 2) (degreeSection A 2 F) ⊔
    zeroScheme _ (twistingSheaf A 2) (degreeSection A 2 G)

def ExpandedIndexTwoHilbert : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (.of k)) [IsProjectiveVariety k p] [Smooth p] (dim : topologicalKrullDim X = 3)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L],
    let LL : X.Modules := L ⊗ L
    Scheme.Modules.IsAmple X L →
    Nonempty (Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3) ≅ LL) →
    let e := intersectionNumber k p (𝟙 X) 3 dim.le (fun _ : Fin 3 => L)
    let T := Stacks.Ample.tensorPowModule X L
    letI (i : ℤ) : (T i).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p (T i)
    (∀ i : ℤ, 6 * eulerCharacteristic k p (T i) = e*i*(i+1)*(i+2) + 6*(i+1)) ∧
    (∀ m : ℕ, 6 * (Module.finrank k (globalSectionsOverField k p (T m)) : ℤ) =
      e*(m:ℤ)*((m:ℤ)+1)*((m:ℤ)+2) + 6*((m:ℤ)+1)) ∧
    (Module.finrank k (globalSectionsOverField k p L) : ℤ) = e+2 ∧
    (Module.finrank k (globalSectionsOverField k p (T 2)) : ℤ) = 4*e+3

def ExpandedIntrinsicTwoQuadrics : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k))
    [IsProjectiveVariety k p] [Smooth p] (dim : topologicalKrullDim X = 3) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L],
    let LL : X.Modules := L ⊗ L
    Scheme.Modules.IsAmple X L → Nonempty (Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3) ≅ LL) →
    intersectionNumber k p (𝟙 X) 3 dim.le (fun _ : Fin 3 => L) = 4 →
    Module.finrank k (globalSectionsOverField k p L) = 6 ∧
    (∃ n : ℕ, ∃ g : X ⟶ AlgebraicGeometry.Proj (polyGrading k n), IsClosedImmersion g ∧
      g ≫ projToSpecCoeff k n = p ∧ Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading k n) 1) ≅ L)) ∧
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5), IsClosedImmersion j ∧ j ≫ projToSpecCoeff k 5 = p ∧
      Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 5) 1) ≅ L) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k 5) 1)) ∧
      ∃ F G : polyGrading k 5 2,
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) k) [F.1,G.1] ∧ j.ker = expandedQuadricsIdeal k F G

def ExpandedSmoothTwoQuadrics : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j] (F G : polyGrading k 5 2),
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) k) [F.1,G.1] →
    j.ker = expandedQuadricsIdeal k F G → Smooth (j ≫ projToSpecCoeff k 5) →
    let p := j ≫ projToSpecCoeff k 5
    let L := (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 5) 1)
    let w := Scheme.Hom.relativeDifferentialForms p 3
    let A := Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2 w
    let LL : X.Modules := L ⊗ L
    IsProjectiveVariety k p ∧ Smooth p ∧ IsIntegral X ∧ ∃ (dim : topologicalKrullDim X = 3)
      (_ : IsProper p) (_ : Stacks.Ample.IsInvertibleModule X L) (_ : Stacks.Ample.IsInvertibleModule X w)
      (_ : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 5) (-2))) ∧
      Nonempty (A ≅ LL) ∧ Scheme.Modules.IsAmple X L ∧ Scheme.Modules.IsAmple X A ∧
      intersectionNumber k p (𝟙 X) 3 dim.le (fun _ : Fin 3 => L) = 4 ∧
      intersectionNumber k p (𝟙 X) 3 dim.le (fun _ : Fin 3 => A) = 32 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L,
        Function.Bijective (fun n : ℤ => n • X.picardClass L h) ∧ MMP.Mori.picardNumber p = 1 ∧
        Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X L h 2) ∧
        ∀ n : ℤ, 0 < n → ∀ (N : X.Modules) (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N),
          Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X N i n) → n ≤ 2

def ExpandedSmoothTwoQuadricsExistence : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k], ∃ F G : polyGrading k 5 2,
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) k) [F.1,G.1] ∧
    Nonempty (expandedQuadricsIdeal k F G).subscheme ∧ Smooth ((expandedQuadricsIdeal k F G).subschemeι ≫ projToSpecCoeff k 5)

example : IndexTwoHilbertStatement.{u} = ExpandedIndexTwoHilbert.{u} := rfl
example : IntrinsicTwoQuadricsRecognitionStatement.{u} = ExpandedIntrinsicTwoQuadrics.{u} := rfl
example : SmoothTwoQuadricsStatement.{u} = ExpandedSmoothTwoQuadrics.{u} := rfl
example : SmoothTwoQuadricsExistenceStatement.{u} = ExpandedSmoothTwoQuadricsExistence.{u} := rfl

end FanoThreefolds.Audit

#print axioms FanoThreefolds.quadricIdeal
#print axioms FanoThreefolds.IsRegularQuadricPair
#print axioms FanoThreefolds.IndexTwoHilbertStatement
#print axioms FanoThreefolds.IntrinsicTwoQuadricsRecognitionStatement
#print axioms FanoThreefolds.HasPolarizedTwoQuadrics
#print axioms FanoThreefolds.TwoQuadricsConclusion
#print axioms FanoThreefolds.SmoothTwoQuadricsStatement
#print axioms FanoThreefolds.SmoothTwoQuadricsExistenceStatement
#print axioms FanoThreefolds.Audit.ExpandedIndexTwoHilbert
#print axioms FanoThreefolds.Audit.ExpandedIntrinsicTwoQuadrics
#print axioms FanoThreefolds.Audit.ExpandedSmoothTwoQuadrics
#print axioms FanoThreefolds.Audit.ExpandedSmoothTwoQuadricsExistence
