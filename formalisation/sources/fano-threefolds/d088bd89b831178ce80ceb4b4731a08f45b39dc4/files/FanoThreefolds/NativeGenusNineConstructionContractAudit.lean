import FanoThreefolds.NativeGenusNineConstructionTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u

namespace FanoThreefolds.PanelE.GenusNine

/-- Independently expand the section ideal, the source structure morphism, both bundles,
the integral intersection numbers, and the Picard group and numerical invariants. -/
def ExpandedGenusNineConstructionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 13)) [IsClosedImmersion i]
    (eqn : Fin 3 → polyGrading K 13 1),
    LinearIndependent K eqn →
    i.ker = (Grassmannian.pluckerMap.{u} 3 6).ker.comap (toOrderedPlucker K) ⊔
      (⨆ t : Fin 3, hyperplaneIdeal K (eqn t)) →
    Smooth (i ≫ projToSpecCoeff K 13) → topologicalKrullDim Y = 3 →
    let base := i ≫ projToSpecCoeff K 13
    let polarization := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 13) (1 : ℤ))
    let topForms := Scheme.Hom.relativeDifferentialForms base 3
    let anti := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 topForms
    IsProjectiveVariety K base ∧ Smooth base ∧ IsIntegral Y ∧
      ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper base)
        (_ : Stacks.Ample.IsInvertibleModule Y polarization)
        (_ : Stacks.Ample.IsInvertibleModule Y topForms)
        (ia : Stacks.Ample.IsInvertibleModule Y anti),
        Nonempty (topForms ≅ (Scheme.Modules.pullback i).obj
          (twistingSheaf (polyGrading K 13) (-1 : ℤ))) ∧ Nonempty (anti ≅ polarization) ∧
        Scheme.Modules.IsAmple Y polarization ∧ Scheme.Modules.IsAmple Y anti ∧
        selfIntersectionNumber K base (𝟙 Y) 3 d.le polarization = 16 ∧
        selfIntersectionNumber K base (𝟙 Y) 3 d.le anti = 16 ∧
        (∀ genus : ℤ, selfIntersectionNumber K base (𝟙 Y) 3 d.le anti = 2 * genus - 2 ↔ genus = 9) ∧
        ∃ p : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf polarization,
          Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass polarization p)) ∧
          MMP.Mori.picardNumber base = 1 ∧
          IsGreatest {n : ℤ | 0 < n ∧ ∃ line : Y.picardGroup,
            Y.picardClass anti ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ anti).2 ia) =
              n • line} 1

theorem genusNineConstruction_contract_eq :
    GenusNineConstructionStatement.{u} = ExpandedGenusNineConstructionStatement.{u} := rfl

#check GenusNineConstructionStatement.{u}
#check ExpandedGenusNineConstructionStatement.{u}
#print axioms genusNineConstruction_contract_eq

end FanoThreefolds.PanelE.GenusNine
