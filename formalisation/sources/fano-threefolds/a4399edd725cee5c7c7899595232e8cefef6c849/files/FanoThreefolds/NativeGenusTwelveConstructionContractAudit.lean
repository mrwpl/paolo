import FanoThreefolds.NativeGenusTwelveConstructionTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u

namespace FanoThreefolds.PanelE.GenusTwelve
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Direct expansion with the integral Plücker immersion, alternating matrices,
geometric maximal rank, all 21 contraction equations and the intrinsic invariants. -/
def ExpandedGenusTwelveConstructionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (p : Y ⟶ Spec (.of K))
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K (Grassmannian.pluckerDim 4 7)))
    [IsClosedImmersion i] (forms : Fin 3 → Matrix (Fin 7) (Fin 7) K),
    let n := Grassmannian.pluckerDim 4 7
    let π := (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison K n).iso.inv ≫
      projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K))
    let I : (AlgebraicGeometry.Proj (polyGrading K n)).IdealSheafData :=
      (Grassmannian.pluckerMap.{u} 4 7).ker.comap π ⊔
        ⨆ b : Fin 3, ⨆ a : Fin 7, PanelG.RegularCut.equationIdeal
          (∑ u : Fin 3 ↪ Fin 7, if u 0 < u 1 ∧ u 2 = a then
            forms b (u 0) (u 1) •
              (⟨MvPolynomial.X (Grassmannian.pluckerIndexEquiv 4 7 u),
                MvPolynomial.isHomogeneous_X K _⟩ : polyGrading K n 1)
            else 0 : polyGrading K n 1)
    ((∀ r x, forms r x x = 0) ∧ (∀ r x y, forms r x y = -forms r y x) ∧
      ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra K E] (t : Fin 3 → E),
        t ≠ 0 → Matrix.rank (∑ r : Fin 3, t r • (forms r).map (algebraMap K E)) = 6) →
    i ≫ projToSpecCoeff K n = p → i.ker = I →
    Smooth p → topologicalKrullDim Y = 3 →
    let H := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K n) (1 : ℤ))
    let topForms := Scheme.Hom.relativeDifferentialForms p 3
    let anti := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 topForms
    (∃ e : Y ≅ I.subscheme, e.hom ≫ I.subschemeι = i ∧
      e.hom ≫ (I.subschemeι ≫ projToSpecCoeff K n) = p ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback
        I.subschemeι).obj (twistingSheaf (polyGrading K n) 1)) ≅ H)) ∧
    IsProjectiveVariety K p ∧ Smooth p ∧ IsIntegral Y ∧
      ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper p)
        (_ : Stacks.Ample.IsInvertibleModule Y H)
        (_ : Stacks.Ample.IsInvertibleModule Y topForms)
        (ha : Stacks.Ample.IsInvertibleModule Y anti),
        Nonempty (topForms ≅ (Scheme.Modules.pullback i).obj
          (twistingSheaf (polyGrading K n) (-1 : ℤ))) ∧ Nonempty (anti ≅ H) ∧
        Scheme.Modules.IsAmple Y H ∧ Scheme.Modules.IsAmple Y anti ∧
        selfIntersectionNumber K p (𝟙 Y) 3 d.le H = 22 ∧
        selfIntersectionNumber K p (𝟙 Y) 3 d.le anti = 22 ∧
        (∀ genus : ℤ, selfIntersectionNumber K p (𝟙 Y) 3 d.le anti = 2 * genus - 2 ↔
          genus = 12) ∧
        ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H,
          Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H h)) ∧
          MMP.Mori.picardNumber p = 1 ∧
          IsGreatest {n : ℤ | 0 < n ∧ ∃ line : Y.picardGroup,
            Y.picardClass anti
              ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ anti).2 ha) =
              n • line} 1

theorem genusTwelveConstruction_contract_eq :
    GenusTwelveConstructionStatement.{u} = ExpandedGenusTwelveConstructionStatement.{u} := rfl

#check GenusTwelveConstructionStatement.{u}
#check ExpandedGenusTwelveConstructionStatement.{u}
#print axioms genusTwelveConstruction_contract_eq

end FanoThreefolds.PanelE.GenusTwelve
