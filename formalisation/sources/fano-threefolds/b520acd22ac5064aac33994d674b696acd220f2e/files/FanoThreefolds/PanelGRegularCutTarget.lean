import FanoThreefolds.QuadricsSuppliedAdjunction
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open scoped BigOperators

universe u
namespace FanoThreefolds.PanelG.RegularCut

@[instance_reducible] noncomputable local instance cutTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

noncomputable abbrev relativeTop {X S : Scheme.{u}} (p : X ⟶ S) (n : ℕ) :=
  Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials p) (n : ℤ)

noncomputable abbrev cutTwist {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (a : ℤ) :=
  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k N) a)

theorem cutBaseInvertible (k : Type u) [Field k] (N : ℕ) (a : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k N))
      (twistingSheaf (polyGrading k N) a) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k N) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k N) a

attribute [local instance] cutBaseInvertible

theorem cutTwistInvertible {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (a : ℤ) :
    Stacks.Ample.IsInvertibleModule X (cutTwist j a) :=
  isInvertible_pullbackObj j _

attribute [local instance] cutTwistInvertible

noncomputable def equationIdeal {k : Type u} [Field k] {N a : ℕ} (F : polyGrading k N a) :
    (AlgebraicGeometry.Proj (polyGrading k N)).IdealSheafData :=
  zeroScheme _ (twistingSheaf (polyGrading k N) (a : ℤ)) (degreeSection (polyGrading k N) a F)

/-- Canonical sheaf and actual conormal determinant of a smooth immersion over a common base. -/
def ConormalAdjunctionStatement : Prop :=
  ∀ (S Y X : Scheme.{u}) (j : X ⟶ Y) [IsImmersion j] (p : Y ⟶ S) (c e : ℕ)
    [SmoothOfRelativeDimension (c + e) p] [SmoothOfRelativeDimension e (j ≫ p)],
    Nonempty ((Scheme.Modules.pullback j).obj (relativeTop p (c + e)) ≅
      Scheme.Modules.exteriorPower (Stacks.Conormal.conormalSheaf j) (c : ℤ) ⊗ relativeTop (j ≫ p) e)

/-- A regular section identifies the actual conormal line of its Cartier zero scheme
with the restricted inverse of the supplied line. -/
def CartierConormalStatement : Prop :=
  ∀ (Y : Scheme.{u}) (L M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    [Stacks.Ample.IsInvertibleModule Y M] (t : L.sections),
    IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t → (M ⊗ L ≅ 𝟙_ Y.Modules) →
    let D := zeroScheme Y L (t.eval (op ⊤))
    Nonempty (Stacks.Conormal.conormalSheaf D.subschemeι ≅ (Scheme.Modules.pullback D.subschemeι).obj M)

/-- Mixed intersections against the genuine subscheme defined by a regular section. -/
def CartierIntersectionStatement : Prop :=
  ∀ (k : Type u) [Field k] (Y Z : Scheme.{u}) (p : Y ⟶ Spec (.of k)) [IsProper p]
    (j : Z ⟶ Y) [IsClosedImmersion j] (n : ℕ) (hd : topologicalKrullDim Z ≤ (n+1 : ℕ))
    (L : Fin (n+1) → Y.Modules) [∀ a, Stacks.Ample.IsInvertibleModule Y (L a)],
    let B := (Scheme.Modules.pullback j).obj (L 0)
    letI : Stacks.Ample.IsInvertibleModule Z B := isInvertible_pullbackObj j (L 0)
    ∀ t : B.sections, IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property t →
    let D := zeroScheme Z B (t.eval (op ⊤))
    ∃ h : topologicalKrullDim D.subscheme ≤ n,
      intersectionNumber k p j (n+1) hd L =
        intersectionNumber k p (D.subschemeι ≫ j) n h (fun a => L a.succ)

/-- All degrees are genuine positive homogeneous forms, all equations constitute a regular
sequence on the polynomial ring, and the given closed immersion has exactly their ideal. -/
def ProjectiveCompleteIntersectionStatement : Prop :=
  ∀ (k : Type u) [Field k] (N c e : ℕ) (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i))
    (X : Scheme.{u}) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    [SmoothOfRelativeDimension e (j ≫ projToSpecCoeff k N)],
    c + e = N → (∀ i, 0 < d i) →
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      (List.ofFn fun i => (F i : MvPolynomial (Fin (N+1)) k)) →
    j.ker = ⨆ i, equationIdeal (F i) →
    Nonempty (relativeTop (j ≫ projToSpecCoeff k N) e ≅ cutTwist j ((∑ i, (d i : ℤ)) - ((N : ℤ)+1))) ∧
      ∃ hd : topologicalKrullDim X ≤ e,
        selfIntersectionNumber k (j ≫ projToSpecCoeff k N) (𝟙 X) e hd (cutTwist j 1) = ∏ i, (d i : ℤ)

def RegularCutInterfaceStatement : Prop :=
  ConormalAdjunctionStatement.{u} ∧ CartierConormalStatement.{u} ∧
    CartierIntersectionStatement.{u} ∧ ProjectiveCompleteIntersectionStatement.{u}

end FanoThreefolds.PanelG.RegularCut

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open scoped BigOperators

universe u
namespace FanoThreefolds.PanelG.RegularCut

@[instance_reducible] noncomputable local instance checksTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

example : ConormalAdjunctionStatement.{u} =
    (∀ (S Y X : Scheme.{u}) (j : X ⟶ Y) [IsImmersion j] (p : Y ⟶ S) (c e : ℕ)
    [SmoothOfRelativeDimension (c + e) p] [SmoothOfRelativeDimension e (j ≫ p)],
    Nonempty ((Scheme.Modules.pullback j).obj (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials p) ((c + e : ℕ) : ℤ)) ≅
      Scheme.Modules.exteriorPower (Stacks.Conormal.conormalSheaf j) (c : ℤ) ⊗ Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (j ≫ p)) (e : ℤ))) := rfl

example : CartierConormalStatement.{u} =
    (∀ (Y : Scheme.{u}) (L M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    [Stacks.Ample.IsInvertibleModule Y M] (t : L.sections),
    IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t → (M ⊗ L ≅ 𝟙_ Y.Modules) →
    let D := zeroScheme Y L (t.eval (op ⊤))
    Nonempty (Stacks.Conormal.conormalSheaf D.subschemeι ≅ (Scheme.Modules.pullback D.subschemeι).obj M)) := rfl

example : CartierIntersectionStatement.{u} =
    (∀ (k : Type u) [Field k] (Y Z : Scheme.{u}) (p : Y ⟶ Spec (.of k)) [IsProper p]
    (j : Z ⟶ Y) [IsClosedImmersion j] (n : ℕ) (hd : topologicalKrullDim Z ≤ (n+1 : ℕ))
    (L : Fin (n+1) → Y.Modules) [∀ a, Stacks.Ample.IsInvertibleModule Y (L a)],
    let B := (Scheme.Modules.pullback j).obj (L 0)
    letI : Stacks.Ample.IsInvertibleModule Z B := isInvertible_pullbackObj j (L 0)
    ∀ t : B.sections, IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property t →
    let D := zeroScheme Z B (t.eval (op ⊤))
    ∃ h : topologicalKrullDim D.subscheme ≤ n,
      intersectionNumber k p j (n+1) hd L =
        intersectionNumber k p (D.subschemeι ≫ j) n h (fun a => L a.succ)) := rfl

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
example : ProjectiveCompleteIntersectionStatement.{u} =
    (∀ (k : Type u) [Field k] (N c e : ℕ) (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i))
    (X : Scheme.{u}) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    [SmoothOfRelativeDimension e (j ≫ projToSpecCoeff k N)],
    c + e = N → (∀ i, 0 < d i) →
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      (List.ofFn fun i => (F i : MvPolynomial (Fin (N+1)) k)) →
    j.ker = ⨆ i, zeroScheme (AlgebraicGeometry.Proj (polyGrading k N)) (twistingSheaf (polyGrading k N) (d i : ℤ)) (degreeSection (polyGrading k N) (d i) (F i)) →
    Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (j ≫ projToSpecCoeff k N)) (e : ℤ) ≅ (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k N) ((∑ i, (d i : ℤ)) - ((N : ℤ)+1)))) ∧
      ∃ hd : topologicalKrullDim X ≤ e,
        selfIntersectionNumber k (j ≫ projToSpecCoeff k N) (𝟙 X) e hd ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k N) 1)) = ∏ i, (d i : ℤ)) := rfl

end FanoThreefolds.PanelG.RegularCut

end
