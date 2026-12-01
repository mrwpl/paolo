import Negativity.TargetInterface
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! The normal-variety base in the locked target is quasi-compact and
quasi-separated. These are exactly the base hypotheses in Stacks
Lemma 29.44.13, projective iff proper and quasi-projective. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

theorem normalVariety_compactSpace
    {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsNormalVariety sX] :
    CompactSpace X := by
  exact QuasiCompact.compactSpace_of_compactSpace sX

theorem normalVariety_quasiSeparatedSpace
    {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsNormalVariety sX] :
    QuasiSeparatedSpace X := by
  exact quasiSeparatedSpace_of_quasiSeparated sX

end Negativity
