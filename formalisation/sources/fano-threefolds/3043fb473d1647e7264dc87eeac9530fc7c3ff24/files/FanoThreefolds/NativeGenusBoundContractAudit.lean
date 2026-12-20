import FanoThreefolds.NativeGenusBoundTarget

open AlgebraicGeometry CategoryTheory
universe u

namespace FanoThreefolds.PanelE.GenusBound

/-- Independent expansion using only the original scheme, the field,
the Picard group, sections and the integer intersection construction. -/
def ExpandedGenusBoundStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (h : topologicalKrullDim Y = 3),
    let L := sheafDual (canonicalBundle f)
    letI il : Stacks.Ample.IsInvertibleModule Y L :=
      PanelG.threefoldAnticanonicalInvertible f h
    let i := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 il
    Scheme.Modules.IsAmple Y L → MMP.Mori.picardNumber f = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ D : Y.picardGroup, Y.picardClass L i = r • D} 1 →
    let n : ℤ := (Module.finrank K (globalSectionsOverField K f L) : ℤ) - 2
    Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass L i)) ∧
    FiniteDimensional K (globalSectionsOverField K f L) ∧
    selfIntersectionNumber K f (𝟙 Y) 3 h.le L = 2 * n - 2 ∧
    (Module.finrank K (globalSectionsOverField K f L) : ℤ) = n + 2 ∧
    2 ≤ n ∧ n ≤ 12 ∧ n ≠ 11 ∧
    (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
     n = 9 ∨ n = 10 ∨ n = 12)

theorem genusBound_contract_eq :
    GenusBoundStatement.{u} = ExpandedGenusBoundStatement.{u} := rfl

#check GenusBoundStatement.{u}
#check ExpandedGenusBoundStatement.{u}
#print axioms genusBound_contract_eq

end FanoThreefolds.PanelE.GenusBound
