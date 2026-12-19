import FanoThreefolds

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.PointPublicAudit

#check @pointBlowupCanonical.{u}
#check @pointBlowupExceptionalIntegral.{u}
#check @isOpen_equalBaseStalks.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [AlgebraicGeometry.IsProjectiveVariety K p] [Smooth p]
    (dimV : topologicalKrullDim V = 3) (a : V) (ha : IsClosed ({a} : Set V)) :
    let J := Scheme.IdealSheafData.vanishingIdeal (⟨{a}, ha⟩ : Closeds V)
    let b := blowUpToBase J
    AlgebraicGeometry.IsProjectiveVariety K (b ≫ p) ∧ Smooth (b ≫ p) ∧
      topologicalKrullDim (blowUp J) = 3 ∧
      Nonempty (Scheme.Hom.relativeDifferentialForms (b ≫ p) 3 ≅
        Stacks.SheafOfModules.schemeTensor (blowUp J)
          ((Scheme.Modules.pullback b).obj (Scheme.Hom.relativeDifferentialForms p 3))
          (Stacks.SheafOfModules.schemeTensor (blowUp J)
            (Stacks.Divisors.divisorSheaf (exceptionalIdeal J))
            (Stacks.Divisors.divisorSheaf (exceptionalIdeal J)))) :=
  pointBlowupCanonical p dimV a ha

example {K : Type u} [Field K] [IsAlgClosed K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [AlgebraicGeometry.IsProjectiveVariety K p] [Smooth p]
    (dimV : topologicalKrullDim V = 3) (a : V) (ha : IsClosed ({a} : Set V)) :
    let J := Scheme.IdealSheafData.vanishingIdeal (⟨{a}, ha⟩ : Closeds V)
    J ≠ ⊥ ∧ IsIntegral (exceptionalIdeal J).subscheme :=
  pointBlowupExceptionalIntegral p dimV a ha

example {V : Scheme.{u}} [IsLocallyNoetherian V] (I J : V.IdealSheafData)
    (incl : I ≤ J) : IsOpen {v : V | AlgebraicGeometry.IdealSheafData.stalk I v =
      AlgebraicGeometry.IdealSheafData.stalk J v} :=
  isOpen_equalBaseStalks I J incl

#print axioms FanoThreefolds.PanelE.pointBlowupCanonical
#print axioms FanoThreefolds.PanelE.pointBlowupExceptionalIntegral
#print axioms FanoThreefolds.PanelE.isOpen_equalBaseStalks

end FanoThreefolds.PanelE.PointPublicAudit
