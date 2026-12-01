import Negativity.ProjectivitySemanticStacksProjective
import Negativity.FiniteMapDegreeSemanticClosedFiberNef
import StacksFrontier.AlgebraicGeometry.AmpleBridge.BaseChange
import StacksFrontier.AlgebraicGeometry.RelativelyAmple.AffineBase
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine

/-!
A relatively ample invertible module becomes ample on a closed integral curve
of any residue-field fiber. The base point need not be closed and its residue
field need not satisfy a separability hypothesis.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

theorem isAmple_on_closedFiberCurve_of_isRelativelyAmple
    {Y X : Scheme.{u}} {f : Y ⟶ X} (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple f L)
    (C : ContractedCurve f) [IsClosedImmersion C.toFiber] :
    Scheme.Modules.IsAmple C.C
      ((Scheme.Modules.pullback C.toFiber).obj
        ((Scheme.Modules.pullback
          (pullback.fst f (X.fromSpecResidueField C.x))).obj L)) := by
  let q := pullback.fst f (X.fromSpecResidueField C.x)
  let g := pullback.snd f (X.fromSpecResidueField C.x)
  let M := (Scheme.Modules.pullback q).obj L
  have hMInv : Stacks.Ample.IsInvertibleModule
      (pullback f (X.fromSpecResidueField C.x)) M :=
    Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback
      q.toLRSHom.toShHom L
  letI : Stacks.Ample.IsInvertibleModule
      (pullback f (X.fromSpecResidueField C.x)) M := hMInv
  have hsq : IsPullback q g f (X.fromSpecResidueField C.x) :=
    IsPullback.of_hasPullback f (X.fromSpecResidueField C.x)
  have hM : Scheme.Modules.IsAmple _ M :=
    Scheme.Modules.isAmple_of_isRelativelyAmple g M
      (Stacks.AmpleBridge.isRelativelyAmple_pullbackModule_of_isPullback
        hsq L hL)
  exact Scheme.Modules.isAmple_pullback_of_isClosedImmersion C.toFiber M hM

theorem stacksProjective_exists_ample_on_closedFiberCurve
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    {f : Y ⟶ X} (hf : AlgebraicGeometry.IsProjective f)
    (C : ContractedCurve f) [IsClosedImmersion C.toFiber] :
    ∃ L : Y.Modules, ∃ hL : Stacks.Ample.IsInvertibleModule Y L,
      letI : Stacks.Ample.IsInvertibleModule Y L := hL
      Scheme.Modules.IsAmple C.C
        ((Scheme.Modules.pullback C.toFiber).obj
          ((Scheme.Modules.pullback
            (pullback.fst f (X.fromSpecResidueField C.x))).obj L)) := by
  obtain ⟨_, L, hL, hrel⟩ :=
    stacksProjective_exists_relativelyAmpleInvertible sY f hf
  exact ⟨L, hL, isAmple_on_closedFiberCurve_of_isRelativelyAmple L hrel C⟩

end Negativity
