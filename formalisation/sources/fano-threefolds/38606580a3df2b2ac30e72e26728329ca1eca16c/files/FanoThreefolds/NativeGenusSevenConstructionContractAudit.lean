import FanoThreefolds.NativeGenusSevenConstructionTarget

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSeven

def ExpandedGenusSevenConstructionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 15)) [IsClosedImmersion i]
    (linearForms : Fin 7 → polyGrading K 15 1),
    LinearIndependent K linearForms →
    i.ker = (⨆ j : Fin 10, PanelG.RegularCut.equationIdeal (cartanQuadrics K j)) ⊔
      (⨆ t : Fin 7, PanelG.RegularCut.equationIdeal (linearForms t)) →
    Smooth (i ≫ projToSpecCoeff K 15) → topologicalKrullDim Y = 3 →
    let p := i ≫ projToSpecCoeff K 15
    let L := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 15) (1 : ℤ))
    let top := Scheme.Hom.relativeDifferentialForms p 3
    let dual := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 top
    IsProjectiveVariety K p ∧ Smooth p ∧ IsIntegral Y ∧
      ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper p)
        (_ : Stacks.Ample.IsInvertibleModule Y L) (_ : Stacks.Ample.IsInvertibleModule Y top)
        (inv : Stacks.Ample.IsInvertibleModule Y dual),
        Nonempty (top ≅ (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 15) (-1 : ℤ))) ∧
        Nonempty (dual ≅ L) ∧ Scheme.Modules.IsAmple Y L ∧ Scheme.Modules.IsAmple Y dual ∧
        selfIntersectionNumber K p (𝟙 Y) 3 d.le L = 12 ∧
        selfIntersectionNumber K p (𝟙 Y) 3 d.le dual = 12 ∧
        (∀ genus : ℤ, selfIntersectionNumber K p (𝟙 Y) 3 d.le dual = 2 * genus - 2 ↔ genus = 7) ∧
        ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L,
          Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass L h)) ∧
          MMP.Mori.picardNumber p = 1 ∧
          IsGreatest {n : ℤ | 0 < n ∧ ∃ c : Y.picardGroup,
            Y.picardClass dual ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ dual).2 inv) = n • c} 1

theorem construction_contract_eq :
    GenusSevenConstructionStatement.{u} = ExpandedGenusSevenConstructionStatement.{u} := rfl

#check GenusSevenConstructionStatement.{u}
#check ExpandedGenusSevenConstructionStatement.{u}
#print axioms construction_contract_eq

end FanoThreefolds.PanelE.GenusSeven
