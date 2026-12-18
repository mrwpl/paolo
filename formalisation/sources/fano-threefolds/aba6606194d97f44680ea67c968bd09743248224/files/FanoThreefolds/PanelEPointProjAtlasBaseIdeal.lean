import FanoThreefolds.PanelEPointCompleteBaseAffineTest
import FanoThreefolds.PanelEPointProjAtlasRestriction
import FanoThreefolds.PanelEPointCoverSections
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSections
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.AffineOpenDeRham

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u

attribute [local instance] recognitionDivisorInvertible

/-- Testing the true base ideal of the dual of the intrinsic canonical sheaf on
an affine open is equivalent to evaluating all original sections on all actual
algebraic three-forms there. Reflexivity here follows from the invertibility of
the canonical sheaf, even when it has no global frame on the chosen chart. -/
theorem canonicalBase_affine_le_iff {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Stacks.Ample.IsInvertibleModule X (canonicalBundle s)]
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (U : X.Opens) (hU : IsAffineOpen U) (J : Ideal Γ(X,U)) :
    (fixedCompleteBaseIdeal (sheafDual (canonicalBundle s))).ideal ⟨U,hU⟩ ≤ J ↔
      ∀ (a : ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s))))
        (w : openThreeForms s U),
        actualDualCoordinates s U hU
          (sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) (le_top : U ≤ ⊤) a) w ∈ J := by
  let W := canonicalBundle s
  let L := sheafDual W
  let e := actualDualCoordinates s U hU
  letI : W.IsQuasicoherent := Scheme.Hom.isQuasicoherent_relativeDifferentialForms s 3
  letI := Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule X W
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} W :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree W 1
  obtain ⟨hfin,hproj⟩ := AlgebraicGeometry.SheafOfModules.module_finite_and_projective_sections W ⟨U,hU⟩
  letI : Module.Finite Γ(X,U) Γ(W,U) := hfin
  letI : Module.Projective Γ(X,U) Γ(W,U) := hproj
  letI : Module.Finite Γ(X,U) (openThreeForms s U) :=
    Module.Finite.equiv (actualThreeForms s U hU).symm
  letI : Module.Projective Γ(X,U) (openThreeForms s U) :=
    Module.Projective.of_equiv (actualThreeForms s U hU).symm
  rw [completeBase_affine_le_iff]
  apply forall_congr'
  intro a
  exact dual_values_mem_iff e (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a) J

end FanoThreefolds.PanelE.PointProjAtlas
