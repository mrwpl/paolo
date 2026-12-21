import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.TautologicalDatumTwistComparison
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleCohomology.KoszulCohomology
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleCohomology.TwistMultiplication
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImage
import StacksFrontier.AlgebraicGeometry.RelativeProjTwistUnit.Basic
import StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.PieceZero
import StacksFrontier.AlgebraicGeometry.SymmetricSituation.DegreeOnePiece
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EmptySupport
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.ProperPushforwardUnconditional

/-! Euler characteristics on a projective bundle of a rank-two module.
We need the three consecutive twists and the pullbacks from the base.
No choice of a decomposition of the module is involved. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectionFormula (tensorRightInvertible higherDirectImageTensorRightIso)
open Stacks.AlgebraicGeometry.ProjectiveBundleCohomology
open Stacks.AlgebraicGeometry.GluedTwistAlgebra (twistDataOfGradedAlgebra)
open Stacks.SymGraded (schemeSheafGradedAlgebra isQuasicoherentPieces_of_isQuasicoherent)
open Stacks.RelativeProj (symGradedBundle)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ruling

attribute [local instance 10001] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {S C : Scheme.{u}}

noncomputable abbrev functions (S : Scheme.{u}) : S.Modules :=
  SheafOfModules.unit S.ringCatSheaf

noncomputable abbrev direct (p : S ⟶ C) (i : ℕ) :=
  (Scheme.Modules.pushforward p).rightDerivedPlus (i : ℤ)

def DirectOnly (p : S ⟶ C) (F : S.Modules) (V : C.Modules) : Prop :=
  Nonempty ((direct p 0).obj F ≅ V) ∧
    ∀ i : ℕ, i ≠ 0 → IsZero ((direct p i).obj F)

def Vanishes (p : S ⟶ C) (F : S.Modules) : Prop :=
  ∀ i : ℕ, IsZero ((direct p i).obj F)

variable {p : S ⟶ C} {F G : S.Modules} {V : C.Modules}

theorem DirectOnly.congr (h : DirectOnly p F V) (e : F ≅ G) : DirectOnly p G V :=
  ⟨⟨(direct p 0).mapIso e.symm ≪≫ h.1.some⟩,
    fun i hi => (h.2 i hi).of_iso ((direct p i).mapIso e.symm)⟩

private theorem coherent_direct (p : S ⟶ C) (t : C ⟶ Spec (.of k))
    [IsProper t] [IsProper (p ≫ t)] (F : S.Modules) [F.IsCoherent] (i : ℕ) :
    ((direct p i).obj F).IsCoherent :=
  ProperCoherenceWitness.higherDirectImageIsCoherent S C p
    (LocallyOfFiniteType.isLocallyNoetherian t) (IsProper.of_comp p t) F inferInstance i

theorem DirectOnly.euler (h : DirectOnly p F V)
    (t : C ⟶ Spec (.of k)) [IsProper t] [IsProper (p ≫ t)]
    [F.IsCoherent] [V.IsCoherent] :
    eulerCharacteristic k (p ≫ t) F = eulerCharacteristic k t V := by
  rw [eulerCharacteristic_eq_finsum_higherDirectImage k p t F, finsum_eq_single _ 0]
  · rw [pow_zero,one_mul]
    exact @eulerCharacteristic_eq_of_iso k _ C t _ _ _ (coherent_direct p t F 0) inferInstance h.1.some
  · intro i ne
    exact (congrArg (fun z : ℤ => (-1 : ℤ)^i * z)
      (eulerCharacteristic_eq_zero_of_isZero k t _ (coherent_direct p t F i) (h.2 i ne))).trans
        (mul_zero _)

theorem Vanishes.euler (h : Vanishes p F)
    (t : C ⟶ Spec (.of k)) [IsProper t] [IsProper (p ≫ t)] [F.IsCoherent] :
    eulerCharacteristic k (p ≫ t) F = 0 := by
  rw [eulerCharacteristic_eq_finsum_higherDirectImage k p t F]
  refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
  exact (congrArg (fun z : ℤ => (-1 : ℤ)^i * z)
    (eulerCharacteristic_eq_zero_of_isZero k t _ (coherent_direct p t F i) (h i))).trans (mul_zero _)

/- The Euler characteristic uses the standard derived category. The
projection formula uses the locally small model. Both compare to the
same right derived functor computed by injective resolutions. -/
private noncomputable def compare_direct (p : S ⟶ C) (i : ℕ) :
    direct p i ≅ Stacks.ProjectionFormula.higherDirectImageFunctor p (i : ℤ) := by
  let a : (Scheme.Modules.pushforward p).rightDerived i ≅ direct p i :=
    Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward p) i
  letI : HasDerivedCategory.{u} S.Modules := Scheme.Modules.hasDerivedCategory S
  letI : HasDerivedCategory.{u} C.Modules := Scheme.Modules.hasDerivedCategory C
  let b : (Scheme.Modules.pushforward p).rightDerived i ≅
      Stacks.ProjectionFormula.higherDirectImageFunctor p (i : ℤ) :=
    Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward p) i
  exact a.symm ≪≫ b

private noncomputable def twist_direct (p : S ⟶ C) (L : C.Modules)
    [Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]
    (i : ℕ) (F : S.Modules) :
    (direct p i).obj ((tensorRightInvertible S ((Scheme.Modules.pullback p).obj L)).obj F) ≅
      (tensorRightInvertible C L).obj ((direct p i).obj F) :=
  (compare_direct p i).app _ ≪≫ (higherDirectImageTensorRightIso p L (i : ℤ)).app F ≪≫
    (tensorRightInvertible C L).mapIso ((compare_direct p i).app F).symm

theorem Vanishes.twist (h : Vanishes p F) (L : C.Modules)
    [Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] :
    Vanishes p ((tensorRightInvertible S ((Scheme.Modules.pullback p).obj L)).obj F) :=
  fun i => ((tensorRightInvertible C L).map_isZero (h i)).of_iso
    (twist_direct p L i F)

theorem pullback_direct (h : DirectOnly p (functions S) (functions C)) (L : C.Modules)
    [Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] :
    DirectOnly p ((Scheme.Modules.pullback p).obj L) L := by
  let P := (Scheme.Modules.pullback p).obj L
  let unit : (tensorRightInvertible S P).obj (functions S) ≅ P :=
    Stacks.SheafOfModules.tensorSheafLeftUnitor S.presheaf S.ringCatSheaf.2 P
  apply DirectOnly.congr _ unit
  refine ⟨⟨twist_direct p L 0 (functions S) ≪≫
    (tensorRightInvertible C L).mapIso h.1.some ≪≫
    Stacks.SheafOfModules.tensorSheafLeftUnitor C.presheaf C.ringCatSheaf.2 L⟩,?_⟩
  exact fun i hi => ((tensorRightInvertible C L).map_isZero (h.2 i hi)).of_iso
    (twist_direct p L i (functions S))

/-- The inverse twist is retained together with its evaluation isomorphism. -/
def BundleRows (p : S ⟶ C) (E : C.Modules) (T : S.Modules) : Prop :=
  Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 T ∧
  DirectOnly p (functions S) (functions C) ∧ DirectOnly p T E ∧
    ∃ N : S.Modules, Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 N ∧
      Nonempty ((tensorRightInvertible S N).obj T ≅ functions S) ∧ Vanishes p N

variable (E : C.Modules) [E.IsQuasicoherent]

noncomputable abbrev ruled := (symGradedBundle E).scheme

noncomputable abbrev projection : ruled E ⟶ C := (symGradedBundle E).toBase

noncomputable abbrev taut (d : ℤ) : (ruled E).Modules :=
  Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeTwist
    (schemeSheafGradedAlgebra E (isQuasicoherentPieces_of_isQuasicoherent E)) d

private theorem bundle_nonnegative (free : Scheme.Modules.IsFiniteLocallyFreeOfRank E 2)
    (d : ℕ) {V : C.Modules} (e : (Scheme.Modules.symmetricAlgebra C E).piece (d : ℤ) ≅ V) :
    DirectOnly (projection E) (taut E d) V := by
  let q := isQuasicoherentPieces_of_isQuasicoherent E
  let D := twistDataOfGradedAlgebra (schemeSheafGradedAlgebra E q)
  refine ⟨⟨zeroIso E q D (n := 1) (by decide) free d ≪≫ e⟩,?_⟩
  intro i hi
  by_cases one : i = 1
  · subst i
    exact isZero_rightDerivedPlus_pushforward_twist_top E q (n := 1) (by decide) free
      D (d : ℤ) (by omega)
  exact isZero_rightDerivedPlus_pushforward_twist_of_ne E q 1 free D (d : ℤ) (i : ℤ)
    (by omega) (by omega)

private theorem inverse_taut :
    Nonempty ((tensorRightInvertible (ruled E) (taut E (-1))).obj (taut E 1) ≅
      functions (ruled E)) := by
  let q := isQuasicoherentPieces_of_isQuasicoherent E
  let D := twistDataOfGradedAlgebra (schemeSheafGradedAlgebra E q)
  letI : IsIso (twistMul D 1 (-1)) :=
    isIso_twistMul D (Stacks.SymGraded.isGeneratedInDegreeOne_schemeSheafGradedAlgebra E q) 1 (-1)
  exact ⟨asIso (twistMul D 1 (-1)) ≪≫
    eqToIso (congrArg D.algebra.piece (show (1 : ℤ) + -1 = 0 by decide)) ≪≫
    Stacks.AlgebraicGeometry.RelativeProjTwistUnit.pieceZeroIsoUnit D⟩

theorem bundle_rows (free : Scheme.Modules.IsFiniteLocallyFreeOfRank E 2) :
    BundleRows (projection E) E (taut E 1) := by
  let q := isQuasicoherentPieces_of_isQuasicoherent E
  let D := twistDataOfGradedAlgebra (schemeSheafGradedAlgebra E q)
  have unit : taut E 0 ≅ functions (ruled E) :=
    Stacks.AlgebraicGeometry.RelativeProjTwistUnit.pieceZeroIsoUnit D
  have base := bundle_nonnegative E free 0 (Stacks.SymGraded.pieceZeroIso E)
  refine ⟨isInvertible_piece E q D 1,base.congr unit,
    bundle_nonnegative E free 1 (Scheme.Modules.symmetricAlgebraPieceOneIso C E),
    taut E (-1),isInvertible_piece E q D (-1),inverse_taut E,?_⟩
  exact fun i => isZero_rightDerivedPlus_twist_neg E q D (n := 1) (by decide) free
    (i := 1) (by decide) (by decide) (i : ℤ)

end FanoThreefolds.PanelE.GenusBound.Ruling
