import FanoThreefolds.NativeGenusBoundModel

open AlgebraicGeometry CategoryTheory
universe u

namespace FanoThreefolds.PanelE.GenusBound

/-- The intrinsic genus bound for all smooth index-one Fano threefolds of
numerical Picard number one, with their given field and structure map. -/
def GenusBoundStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    let g := anticanonicalGenus s
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A a)) ∧
    FiniteDimensional k (globalSectionsOverField k s A) ∧
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 * g - 2 ∧
    (Module.finrank k (globalSectionsOverField k s A) : ℤ) = g + 2 ∧
    2 ≤ g ∧ g ≤ 12 ∧ g ≠ 11 ∧ allowed g

end FanoThreefolds.PanelE.GenusBound
