import FanoThreefolds.QuadricsNumericsPolynomial
import FanoThreefolds.RecognitionSectionsCohomology
import FanoThreefolds.QuadricsCurves
import FanoThreefolds.CubicNumericalPicard
import FanoThreefolds.PanelGRegularCutTarget

/-! The common geometric assertions are independent. Each quantifies over its own
base, scheme and sheaves, so the hypotheses of one application do not restrict another. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.SheafOfModules.Invertible (tensorPower)
open MMP.Mori (ProperCurve NumericalCurveClasses)
open scoped BigOperators

universe u v w i j
namespace FanoThreefolds.PanelG.SharedGeometry
open FanoThreefolds.PanelG.RegularCut

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

@[instance_reducible] private noncomputable local instance geometryTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

/-- All integral powers on a proper scheme, including the leading intersection coefficient. -/
def EulerIntersection : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) (hd : topologicalKrullDim X = (d : WithBot ℕ∞))
    (H : X.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H],
    ∃ p : Polynomial ℚ, p.degree ≤ (d : WithBot ℕ) ∧
      (∀ n : ℤ, p.eval (n : ℚ) =
        ((@eulerCharacteristic k _ X s _ (tensorPower X.presheaf X.ringCatSheaf.2 H n)
          (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _) : ℤ) : ℚ)) ∧
      (selfIntersectionNumber k s (𝟙 X) d hd.le H : ℚ) = (d.factorial : ℚ) * p.coeff d

/-- Vanishing for every representative of the inverse line in every degree other than three. -/
def NegativeCohomology : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (_hd : topologicalKrullDim X = 3) [CharZero k]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L],
    Stacks.Ample.IsAmple X L → ∀ {G : X.Modules}, (G ≅ sheafDual L) →
      ∀ q : ℕ, q ≠ 3 → Subsingleton (cohomologyOverField k s G q)

/-- The degree-two restriction test, including nonreduced subschemes and curves. -/
def GenusOneSeparation : Prop :=
  ∀ {k : Type u} [Field k] {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f]
    (hd : topologicalKrullDim C = 1),
    Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1 →
    genus f = 1 →
    Nonempty (Stacks.Duality.dualizingSheafOverField f ≅ SheafOfModules.unit C.ringCatSheaf) →
    ∀ (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L], Scheme.Modules.IsAmple C L →
      3 ≤ invertibleCurveDegree k f hd.le L → SurjectsOnDegreeTwo f L

/-- Degree against the ample integral generator identifies numerical curves with ℝ. -/
def GeneratorDegree : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H] (_C : ProperCurve s),
    Scheme.Modules.IsAmple X H →
    Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
      Function.Bijective (NumericalCurveClasses.degree s H) ∧ MMP.Mori.picardNumber s = 1

/-- Cartier adjunction on the zero scheme of the specified regular section. -/
def CartierCanonical : Prop :=
  ∀ {S Y : Scheme.{u}} (p : Y ⟶ S) (e : ℕ) [SmoothOfRelativeDimension (1+e) p]
    (L M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] [Stacks.Ample.IsInvertibleModule Y M]
    (t : L.sections), IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t →
    (M ⊗ L ≅ 𝟙_ Y.Modules) →
    let D := zeroScheme Y L (t.eval (op ⊤))
    ∀ [SmoothOfRelativeDimension e (D.subschemeι ≫ p)],
      Nonempty ((Scheme.Modules.pullback D.subschemeι).obj (relativeTop p (1+e)) ≅
        (Scheme.Modules.pullback D.subschemeι).obj M ⊗ relativeTop (D.subschemeι ≫ p) e)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
/-- The supplied immersion, its kernel ideal, the canonical twist and the cube of O(1). -/
def ThreefoldIntersection : Prop :=
  ∀ {k : Type u} [Field k] (c : ℕ) (d : Fin c → ℕ)
    (F : ∀ i, polyGrading k (c+3) (d i)) {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (c+3))) [IsClosedImmersion j]
    [SmoothOfRelativeDimension 3 (j ≫ projToSpecCoeff k (c+3))],
    (∀ i, 0 < d i) →
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (c+3+1)) k) (List.ofFn fun i => (F i).val) →
    j.ker = ⨆ i, equationIdeal (F i) →
    Nonempty (canonicalBundle (j ≫ projToSpecCoeff k (c+3)) ≅
      cutTwist j ((∑ i, (d i : ℤ)) - ((c:ℤ)+4))) ∧
    ∃ hd : topologicalKrullDim X ≤ 3,
      selfIntersectionNumber k (j ≫ projToSpecCoeff k (c+3)) (𝟙 X) 3 hd (cutTwist j 1) = ∏ i, (d i : ℤ)

/-- A complete pullback that separates all degree-two subschemes gives a closed immersion. -/
def CompleteImmersion : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (q : Y ⟶ Spec (.of k)) [IsSeparated q]
    (j : X ⟶ Y), j ≫ q = s → ∀ (L : Y.Modules) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A], ((Scheme.Modules.pullback j).obj L ≅ A) →
    Function.Surjective (pullbackSectionTop j L) → SurjectsOnDegreeTwo s A → IsClosedImmersion j

end FanoThreefolds.PanelG.SharedGeometry
