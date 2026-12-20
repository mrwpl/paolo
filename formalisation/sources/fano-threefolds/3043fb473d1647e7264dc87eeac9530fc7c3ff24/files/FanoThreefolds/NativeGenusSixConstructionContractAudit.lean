import FanoThreefolds.NativeGenusSixConstructionTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u

namespace FanoThreefolds.PanelE.GenusSix

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

/-- Independent expansion on the supplied scheme, with the free vertex variable,
three linear equations, the quadratic section on their common linear space,
the literal closed image, and the intrinsic third differential forms. -/
def ExpandedGenusSixConstructionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (p : Y ⟶ Spec (.of K)) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 10))
    [IsClosedImmersion i] (forms : Fin 3 → polyGrading K 10 1),
    let plane : (AlgebraicGeometry.Proj (polyGrading K 10)).IdealSheafData :=
      ⨆ a : Fin 3, PanelG.RegularCut.equationIdeal (forms a)
    let degreeTwo := (Scheme.Modules.pullback plane.subschemeι).obj (twistingSheaf (polyGrading K 10) 2)
    letI : Stacks.Ample.IsInvertibleModule plane.subscheme degreeTwo :=
      PanelG.RegularCut.cutTwistInvertible plane.subschemeι 2
    ∀ q : Γ(degreeTwo, ⊤),
      let quad := zeroScheme plane.subscheme degreeTwo q
      let closedIntersection : (AlgebraicGeometry.Proj (polyGrading K 10)).IdealSheafData :=
        (⨆ a : Fin 5, PanelG.RegularCut.equationIdeal
          (⟨MvPolynomial.rename (Fin.succ : Fin 10 → Fin 11) (PanelB.pluckerQuadrics K a).val,
            MvPolynomial.IsHomogeneous.rename_isHomogeneous (PanelB.pluckerQuadrics K a).property⟩ :
            polyGrading K 10 2)) ⊔ (quad.subschemeι ≫ plane.subschemeι).ker
      LinearIndependent K forms → i ≫ projToSpecCoeff K 10 = p → i.ker = closedIntersection →
      Smooth p → topologicalKrullDim Y = 3 →
      let H := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 10) (1 : ℤ))
      let omega := Scheme.Hom.relativeDifferentialForms p 3
      let anticanonical := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 omega
      (∃ e : Y ≅ closedIntersection.subscheme, e.hom ≫ closedIntersection.subschemeι = i ∧
        e.hom ≫ (closedIntersection.subschemeι ≫ projToSpecCoeff K 10) = p ∧
        Nonempty ((Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback
          closedIntersection.subschemeι).obj (twistingSheaf (polyGrading K 10) 1)) ≅ H)) ∧
      IsProjectiveVariety K p ∧ Smooth p ∧ IsIntegral Y ∧
        ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper p)
          (_ : Stacks.Ample.IsInvertibleModule Y H)
          (_ : Stacks.Ample.IsInvertibleModule Y omega)
          (ha : Stacks.Ample.IsInvertibleModule Y anticanonical),
          Nonempty (omega ≅ (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 10) (-1 : ℤ))) ∧
          Nonempty (anticanonical ≅ H) ∧ Scheme.Modules.IsAmple Y H ∧
          Scheme.Modules.IsAmple Y anticanonical ∧
          selfIntersectionNumber K p (𝟙 Y) 3 d.le H = 10 ∧
          selfIntersectionNumber K p (𝟙 Y) 3 d.le anticanonical = 10 ∧
          (∀ genus : ℤ, selfIntersectionNumber K p (𝟙 Y) 3 d.le anticanonical = 2 * genus - 2 ↔
            genus = 6) ∧
          ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H,
            Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H h)) ∧
            MMP.Mori.picardNumber p = 1 ∧
            IsGreatest {n : ℤ | 0 < n ∧ ∃ line : Y.picardGroup,
              Y.picardClass anticanonical
                ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ anticanonical).2 ha) =
                n • line} 1

theorem genusSixConstruction_contract_eq :
    GenusSixConstructionStatement.{u} = ExpandedGenusSixConstructionStatement.{u} := rfl

#check GenusSixConstructionStatement.{u}
#check ExpandedGenusSixConstructionStatement.{u}
#print axioms genusSixConstruction_contract_eq

end FanoThreefolds.PanelE.GenusSix
