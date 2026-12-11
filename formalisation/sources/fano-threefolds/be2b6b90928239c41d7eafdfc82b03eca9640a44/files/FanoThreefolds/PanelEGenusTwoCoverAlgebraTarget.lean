import FanoThreefolds.PanelEGenusTwoMap
import FanoThreefolds.DoubleCoverAlgebraCore
import FanoThreefolds.DoubleCoverAlgebraTrace
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelE

local instance coverBaseIntegral (k : Type u) [Field k] : IsIntegral (DoubleSolidBase k) :=
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
local instance coverBaseSmooth (k : Type u) [Field k] : Smooth (projToSpecCoeff k 3) :=
  Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 3
local instance coverBaseNormal (k : Type u) [Field k] : IsNormal (DoubleSolidBase k) :=
  isNormal_of_isRegular _ (isRegular_of_smooth_over_field (projToSpecCoeff k 3))

/-- An actual normalized-trace splitting, with its genuine unit and odd inclusions,
and sectionwise multiplication in the even summand on every open, including branch points.
This does not yet assert a sextic equation, branch smoothness, or a cyclic model isomorphism. -/
def GenusTwoCoverAlgebraData {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (π : X ⟶ DoubleSolidBase k) [IsFinite π] [IsDominant π] : Prop :=
  let τ := doubleCoverTrace (projToSpecCoeff k 3) π
  ∃ (b : kernel τ ≅ doubleSolidTwist k (-3))
    (e : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ≅
      doubleCoverStructure (DoubleSolidBase k) ⊞ doubleSolidTwist k (-3)),
    doubleCoverUnitHom π ≫ τ = 𝟙 _ ∧
    biprod.inl ≫ e.inv = doubleCoverUnitHom π ∧
    biprod.inr ≫ e.inv = b.inv ≫ kernel.ι τ ∧
    ∀ (U : (DoubleSolidBase k).Opens) (x y : Γ(X, π ⁻¹ᵁ U)),
      τ.val.app (op U) x = 0 → τ.val.app (op U) y = 0 →
      x * y = π.app U (τ.val.app (op U) (x * y))

/-- The cover algebra for any actual polarized finite-flat double map with anticanonical volume two. -/
def GenusTwoCoverAlgebraForMapStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI inv : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    Scheme.Modules.IsAmple X A →
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    ∀ (π : X ⟶ DoubleSolidBase k) [IsFinite π] [IsDominant π],
      π ≫ projToSpecCoeff k 3 = s →
      Nonempty ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 1) ≅ A) →
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 → GenusTwoCoverAlgebraData π

/-- No extra generation, section-count, trace-splitting or Picard-generator assumption is allowed. -/
def GenusTwoIntrinsicCoverAlgebraStatement : Prop :=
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
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) ∧
    ∃ π : X ⟶ DoubleSolidBase k,
      π ≫ projToSpecCoeff k 3 = s ∧
      Nonempty ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 1) ≅ A) ∧
      Function.Bijective (pullbackSectionTop π (doubleSolidTwist k 1)) ∧
      ∃ (hf : IsFinite π) (hd : IsDominant π),
        letI := hf
        letI := hd
        Flat π ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 ∧ GenusTwoCoverAlgebraData π

def GenusTwoCoverAlgebraStatement : Prop :=
  GenusTwoCoverAlgebraForMapStatement.{u} ∧ GenusTwoIntrinsicCoverAlgebraStatement.{u}

-- Expanded contract: use the full two input/quantifier blocks rather than aliasing the package.
def ExpandedGenusTwoCoverAlgebraStatement : Prop :=
  (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI inv : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    Scheme.Modules.IsAmple X A → selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    ∀ (π : X ⟶ DoubleSolidBase k) [IsFinite π] [IsDominant π],
      π ≫ projToSpecCoeff k 3 = s →
      Nonempty ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 1) ≅ A) →
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 →
      let τ := doubleCoverTrace (projToSpecCoeff k 3) π
      ∃ (b : kernel τ ≅ doubleSolidTwist k (-3))
        (e : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ≅
          doubleCoverStructure (DoubleSolidBase k) ⊞ doubleSolidTwist k (-3)),
        doubleCoverUnitHom π ≫ τ = 𝟙 _ ∧ biprod.inl ≫ e.inv = doubleCoverUnitHom π ∧
        biprod.inr ≫ e.inv = b.inv ≫ kernel.ι τ ∧
        ∀ (U : (DoubleSolidBase k).Opens) (x y : Γ(X, π ⁻¹ᵁ U)),
          τ.val.app (op U) x = 0 → τ.val.app (op U) y = 0 →
          x * y = π.app U (τ.val.app (op U) (x * y))) ∧
  (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI inv : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let c := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ l : X.picardGroup, X.picardClass A c = n • l} 1 →
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    Module.finrank k (globalSectionsOverField k s A) = 4 ∧
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) ∧
    ∃ π : X ⟶ DoubleSolidBase k,
      π ≫ projToSpecCoeff k 3 = s ∧
      Nonempty ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 1) ≅ A) ∧
      Function.Bijective (pullbackSectionTop π (doubleSolidTwist k 1)) ∧
      ∃ (hf : IsFinite π) (hd : IsDominant π),
        letI := hf
        letI := hd
        Flat π ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 ∧ GenusTwoCoverAlgebraData π)

example : GenusTwoCoverAlgebraStatement.{u} = ExpandedGenusTwoCoverAlgebraStatement.{u} := rfl
end FanoThreefolds.PanelE
