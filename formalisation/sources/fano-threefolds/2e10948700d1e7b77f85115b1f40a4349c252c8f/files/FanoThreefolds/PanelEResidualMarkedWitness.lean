import FanoThreefolds.PanelEResidualDoubledNonPair
import FanoThreefolds.PanelEResidualSmallAmpleEmbedding

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Ample (tensorPowModule)

noncomputable section
namespace FanoThreefolds.PanelE
universe u
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible

/-- A counterexample to the original generation statement supplies the actual
small-dimensional complete base, a nonzero section, and a closed marked double
point on one and the same properly polarized embedding of the given threefold. -/
theorem anticanonicalFailure_polarized_marked_witness
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [pr : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI inv := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    let I := fixedCompleteBaseIdeal A
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ D : X.picardGroup, X.picardClass A cls = r • D} 1 →
    ¬ GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) →
      topologicalKrullDim I.subscheme ≤ 1 ∧
      ∃ (v : Γ(A,⊤)) (_ : v ≠ 0) (x : X) (_ : IsClosed ({x} : Set X)),
        AlgebraicGeometry.IdealSheafData.stalk I x ≤ maximalIdeal (X.presheaf.stalk x)^2 ∧
        ∃ (m : ℕ) (_ : 0 < m) (n : ℕ) (j : X ⟶ Proj (polyGrading k n)),
          IsClosedImmersion j ∧ j ≫ projToSpecCoeff k n = s ∧
          Nonempty (tensorPowModule X A (m : ℤ) ≅ smallAmpleHyperplane j) := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  let I := fixedCompleteBaseIdeal A
  letI : IsProper s := isProper_of_isProjectiveMorphism s pr.isProjective
  refine fun amp rho idx fails => ?_
  have small := anticanonicalBaseSubscheme_dimension_le_one s dim amp rho idx I.subscheme I.subschemeι
    ((fixedCompleteBaseIdeal_le_iff A I).mp le_rfl)
  obtain ⟨x,hx,_,_,twice⟩ := anticanonicalFailure_hasClosedDoubledNonTwoGeneratedStalk s dim amp rho idx fails
  obtain ⟨v,_,live,_⟩ := exists_anticanonicalRegularPair s dim amp rho idx
  exact ⟨small,v.eval (op ⊤),live,x,hx,twice,residualSmallAmple_exists_polarized_embedding s A amp⟩

end FanoThreefolds.PanelE
