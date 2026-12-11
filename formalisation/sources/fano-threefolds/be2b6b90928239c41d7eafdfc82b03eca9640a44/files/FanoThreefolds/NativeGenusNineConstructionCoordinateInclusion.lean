import FanoThreefolds.NativeGenusNineConstructionTwists
import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.APIGenusEightConstructionUnit32

open AlgebraicGeometry CategoryTheory MvPolynomial
open FanoThreefolds.PanelB.LinearSection
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelE.GenusNine
attribute [local instance] MvPolynomial.gradedAlgebra

namespace LinearAmbient
variable (k : Type u) [Field k]

noncomputable def coordinates : Fin 15 → One k 13 := Fin.lastCases 0 (variableForm k 13)

theorem coordinates_span : Submodule.span k (Set.range (coordinates k)) = ⊤ := by
  apply top_unique
  rw [← (variableBasis k 13).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castSucc, by simp [coordinates, variableBasis_apply]⟩

noncomputable abbrev inclusion := embedding (coordinates k) (coordinates_span k)

@[reassoc] theorem inclusion_over :
    inclusion k ≫ projToSpecCoeff k 14 = projToSpecCoeff k 13 := embedding_over _ _

variable {k}
noncomputable def liftForm (l : One k 13) : One k 14 :=
  Classical.choose (linearPart_surjective (coordinates k) (coordinates_span k) l)

theorem restrict_liftForm (l : One k 13) :
    restrictForm (coordinates k) (liftForm l) = l :=
  Classical.choose_spec (linearPart_surjective (coordinates k) (coordinates_span k) l)

theorem liftForm_ideal (l : One k 13) :
    (FanoThreefolds.PanelE.API20261208.GenusEight.Frame.rowIdeal (liftForm l)).comap (inclusion k) =
      hyperplaneIdeal k l := by
  change (equationIdeal 14 1 (liftForm l)).comap (inclusion k) = equationIdeal 13 1 l
  rw [equation_comap, restrict_liftForm]

variable {Z : Scheme.{u}} (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 13))

theorem stepIdeal_eq (l : One k 13) :
    FanoThreefolds.PanelE.API20261208.GenusEight.Frame.stepIdeal (j ≫ inclusion k) (liftForm l) =
      (hyperplaneIdeal k l).comap j := by
  unfold FanoThreefolds.PanelE.API20261208.GenusEight.Frame.stepIdeal
  rw [Scheme.IdealSheafData.comap_comp, liftForm_ideal]

noncomputable def twistIsoOnSource (a : ℤ) :
    FanoThreefolds.PanelE.API20261208.GenusEight.Frame.pol (j ≫ inclusion k) a ≅ sectionTwist j a :=
  ((Scheme.Modules.pullbackComp j (inclusion k)).app _).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (twistIso (coordinates k) (coordinates_span k) a)

end LinearAmbient
end FanoThreefolds.PanelE.GenusNine
