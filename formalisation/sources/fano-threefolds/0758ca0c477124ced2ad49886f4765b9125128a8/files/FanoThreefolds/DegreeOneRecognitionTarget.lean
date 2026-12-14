import FanoThreefolds.PanelBRemainingProposals

open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u

namespace FanoThreefolds.PanelB.DegreeOne

@[instance_reducible] noncomputable local instance apiDegreeOneTargetMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The exact accepted intrinsic degree-one recognition endpoint. -/
def APIDegreeOneRecognitionTarget : Prop := IntrinsicDegreeOneRecognitionStatement.{u}

/-- Literal independent expansion copied from the accepted production statement. -/
def ExpandedAPIDegreeOneRecognitionTarget : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
    Scheme.Modules.IsAmple X H →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    Nonempty (sheafDual (Scheme.Hom.relativeDifferentialForms s 3) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 →
    Module.finrank k (globalSectionsOverField k s H) = 3 ∧
      ∃ F : SexticEquation k,
        (F.polynomial.coeff (Finsupp.single (3 : Fin 5) 3) ≠ 0 ∧
          F.polynomial.coeff (Finsupp.single (4 : Fin 5) 2) ≠ 0 ∧ Smooth F.toSpec) ∧
        ∃ e : X ≅ F.model, e.hom ≫ F.toSpec = s ∧
          Nonempty ((Scheme.Modules.pullback e.hom).obj (twistingSheaf F.grading 1) ≅ H)

set_option maxRecDepth 12000 in
example : APIDegreeOneRecognitionTarget.{u} = ExpandedAPIDegreeOneRecognitionTarget.{u} := rfl

set_option maxRecDepth 12000 in
example : APIDegreeOneRecognitionTarget.{u} = ExpandedIntrinsicDegreeOneRecognition.{u} := rfl

end FanoThreefolds.PanelB.DegreeOne
