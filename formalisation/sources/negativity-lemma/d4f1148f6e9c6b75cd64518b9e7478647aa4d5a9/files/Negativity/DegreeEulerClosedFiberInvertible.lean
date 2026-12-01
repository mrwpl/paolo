import Negativity.DegreeEulerClosedFiberAmple

/-! An actual ample invertible module on each closed curve in a residue-field
fiber of a conventional projective morphism. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

theorem stacksProjective_exists_ampleInvertible_on_closedFiberCurve
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    {f : Y ⟶ X} (hf : AlgebraicGeometry.IsProjective f)
    (C : ContractedCurve f) [IsClosedImmersion C.toFiber] :
    ∃ A : C.C.Modules, ∃ hA : Stacks.Ample.IsInvertibleModule C.C A,
      letI : Stacks.Ample.IsInvertibleModule C.C A := hA
      Scheme.Modules.IsAmple C.C A := by
  obtain ⟨L, hL, hAmp⟩ :=
    stacksProjective_exists_ample_on_closedFiberCurve sY hf C
  letI : Stacks.Ample.IsInvertibleModule Y L := hL
  let q := pullback.fst f (X.fromSpecResidueField C.x)
  let M := (Scheme.Modules.pullback q).obj L
  let A := (Scheme.Modules.pullback C.toFiber).obj M
  letI : Stacks.Ample.IsInvertibleModule
      (pullback f (X.fromSpecResidueField C.x)) M :=
    Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback
      q.toLRSHom.toShHom L
  have hA : Stacks.Ample.IsInvertibleModule C.C A :=
    Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback
      C.toFiber.toLRSHom.toShHom M
  exact ⟨A, hA, hAmp⟩

end Negativity
