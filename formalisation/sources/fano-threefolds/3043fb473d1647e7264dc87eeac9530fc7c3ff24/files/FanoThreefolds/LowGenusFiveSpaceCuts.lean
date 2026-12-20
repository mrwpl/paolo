import FanoThreefolds.PanelEGenusFiveModel

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] quadrics_cut_locallyOfFiniteType

/-- An actual three-dimensional closed subscheme of polynomial five-space
cannot lie on three equations forming a regular sequence. -/
theorem no_regular_triple_in_projective_five {k : Type u} [Field k]
    {Y : Scheme.{u}} [Nonempty Y] (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 5))
    [IsClosedImmersion i] (dim : topologicalKrullDim Y = 3)
    (d : Fin 3 → ℕ) (F : ∀ a, polyGrading k 5 (d a))
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) k) (List.ofFn fun a => (F a).val))
    (equations : ∀ a, equationIdeal (F a) ≤ i.ker) : False := by
  let J := ⨆ a, equationIdeal (F a)
  let j := J.subschemeι
  letI : IsClosedImmersion j := IsClosedImmersion.instSubschemeι J
  letI : LocallyOfFiniteType (projToSpecCoeff k 5) :=
    (Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 5).toLocallyOfFiniteType
  letI : LocallyOfFiniteType (j ≫ projToSpecCoeff k 5) :=
    locallyOfFiniteType_comp j (projToSpecCoeff k 5)
  have t := projectiveCutTower d F j reg J.ker_subschemeι
  have inc : J ≤ i.ker := iSup_le equations
  obtain ⟨g,hg⟩ := (factorsThrough_ideal_iff_ideal_le_ker J i).2 inc
  change g ≫ j = i at hg
  letI : IsClosedImmersion (g ≫ j) := hg.symm ▸ ‹IsClosedImmersion i›
  letI : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g j
  letI : Nonempty J.subscheme := Nonempty.map (fun y : Y => g y) ‹Nonempty Y›
  have rel := GenusFive.towerRelativeDimension t 2 (by simp only [formList,List.length_ofFn] <;> decide)
  have smaller : topologicalKrullDim J.subscheme = 2 :=
    (topologicalKrullDim_eq_of_relativeDimension (j ≫ projToSpecCoeff k 5) rel).trans (by norm_num)
  have bound := g.isClosedEmbedding.isInducing.topologicalKrullDim_le
  rw [dim,smaller] at bound
  exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 2) bound

end FanoThreefolds.PanelE.LowGenus
