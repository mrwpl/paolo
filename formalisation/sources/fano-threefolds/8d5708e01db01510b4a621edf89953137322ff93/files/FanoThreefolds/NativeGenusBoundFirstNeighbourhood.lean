import FanoThreefolds.QuadricsImageIdentification
import StacksFrontier.AlgebraicGeometry.Divisors.NormalSheaf
import StacksFrontier.AlgebraicGeometry.Pushout.ThickeningPushout
import StacksFrontier.AlgebraicGeometry.Thickenings.FirstOrderConormalInclusion
import StacksFrontier.AlgebraicGeometry.Thickenings.InfinitesimalConormalSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Thickenings

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

@[instance_reducible] noncomputable local instance firstOrderTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C Y : Scheme.{u}}

set_option maxHeartbeats 450000 in
/-- The canonical first neighbourhood of a closed immersion, together with
the original conormal sheaf on its square-zero layer. -/
theorem first_neighbourhood (i : C ⟶ X) [IsClosedImmersion i] :
    ∃ (Y : Scheme.{u}) (j : C ⟶ Y) (b : Y ⟶ X),
      IsClosedImmersion j ∧ IsClosedImmersion b ∧ j ≫ b = i ∧
      topologicalKrullDim Y = topologicalKrullDim C ∧ i.ker ^ 2 ≤ b.ker ∧
      Nonempty (Stacks.ClosedImmersion.idealSheaf j.toLRSHom.toShHom ≅
        (Scheme.Modules.pushforward j).obj (Stacks.Conormal.conormalSheaf i)) := by
  let Y := nthOrderInfinitesimalNeighbourhood i 1
  let j : C ⟶ Y := nthOrderInclusion i 1
  let b : Y ⟶ X := nthOrderToBase i 1
  have closed : IsClosedImmersion b := by
    letI : IsIso i.coborderRange.ι := Stacks.Divisors.isIso_coborderRange_ι i
    unfold b
    rw [nthOrderToBase_eq]
    infer_instance
  have sq : j.ker ^ 2 = ⊥ := (nthOrderInclusion_isFirstOrderThickening i).2
  have eq : j ≫ b = i := nthOrderInclusion_toBase i 1
  have homeo : IsHomeomorph j.base := (nthOrderInclusion_isThickening i 1).isHomeomorph
  have le : i.ker ^ 2 ≤ b.ker := ker_pow_le_ker_of_comm_square i j (𝟙 C) b 2
    (eq.trans (Category.id_comp i).symm) sq
  let α := Stacks.ConormalSequenceTwoImmersions.conormalTransitivityMap j i b eq
  letI : IsIso α := isIso_conormalTransitivityMap_nthOrderInclusion i
  let e : schemeConormalSheaf j ≅ Stacks.Conormal.conormalSheaf i :=
    Stacks.Immersion.conormalSheafSelfIso j ≪≫ (asIso α).symm
  exact ⟨Y,j,b,inferInstance,closed,eq,(IsHomeomorph.topologicalKrullDim_eq _ homeo).symm,le,
    ⟨firstOrderConormalIso j sq ≪≫ (Scheme.Modules.pushforward j).mapIso e⟩⟩

set_option maxHeartbeats 650000 in
/-- Euler additivity for a closed subscheme whose ideal is obtained by
pushing forward a coherent module. The twist can be any invertible sheaf
on the thickening. -/
theorem first_order_euler (q : Y ⟶ Spec (.of k)) [IsProper q]
    (j : C ⟶ Y) [IsClosedImmersion j] (E : C.Modules) [E.IsCoherent]
    (ideal : Stacks.ClosedImmersion.idealSheaf j.toLRSHom.toShHom ≅ (Scheme.Modules.pushforward j).obj E)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] [L.IsCoherent]
    [hT : ((Scheme.Modules.pullback j).obj L).IsCoherent]
    (hET : (E ⊗ (Scheme.Modules.pullback j).obj L : C.Modules).IsCoherent) :
    eulerCharacteristic k q L =
      @eulerCharacteristic k _ C (j ≫ q) _ (E ⊗ (Scheme.Modules.pullback j).obj L) hET +
      eulerCharacteristic k (j ≫ q) ((Scheme.Modules.pullback j).obj L) := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsLocallyNoetherian C := isLocallyNoetherian_of_isClosedImmersion j
  let I := Stacks.ClosedImmersion.idealSheaf j.toLRSHom.toShHom
  let O := _root_.SheafOfModules.unit Y.ringCatSheaf
  let OC := _root_.SheafOfModules.unit C.ringCatSheaf
  let A := (Scheme.Modules.pushforward j).obj OC
  let B := (Scheme.Modules.pushforward j).obj E
  letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k q
  letI : OC.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (j ≫ q)
  letI : A.IsCoherent := Stacks.Chow.isCoherent_pushforwardStructureSheaf j
  letI : B.IsCoherent := isCoherent_pushforward_of_isClosedImmersion j E
  letI : I.IsCoherent := Stacks.AlgebraicGeometry.ProperMapping.isCoherent_kernel_modules
    (inferInstanceAs O.IsCoherent) (inferInstanceAs A.IsCoherent)
    (_root_.SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom)
  let T := (Stacks.SheafOfModules.Tensor.sheafTensor Y.sheaf).flip.obj L
  letI : T.IsEquivalence :=
    Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule Y L
  letI : (T.obj I).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace I L
  letI : (T.obj O).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace O L
  letI : (T.obj A).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace A L
  letI : (T.obj B).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace B L
  have ses := (Stacks.Cohomology.AmpleH1.shortExact_idealSheaf j).map_of_exact T
  have he := @eulerCharacteristic_add_of_shortExact k _ Y q _ _ ses
    (inferInstanceAs (T.obj I).IsCoherent) (inferInstanceAs (T.obj O).IsCoherent)
    (inferInstanceAs (T.obj A).IsCoherent)
  change eulerCharacteristic k q (T.obj O) =
    eulerCharacteristic k q (T.obj I) + eulerCharacteristic k q (T.obj A) at he
  have mid : eulerCharacteristic k q (T.obj O) = eulerCharacteristic k q L :=
    eulerCharacteristic_unit_tensorSheaf k q L inferInstance inferInstance
  have last : eulerCharacteristic k q (T.obj A) =
      eulerCharacteristic k (j ≫ q) ((Scheme.Modules.pullback j).obj L) :=
    eulerCharacteristic_tensorSheaf_pushforward_unit_of_isClosedImmersion k j q L
      inferInstance inferInstance inferInstance hT
  have first : eulerCharacteristic k q (T.obj I) = eulerCharacteristic k q (T.obj B) :=
    eulerCharacteristic_eq_of_iso k q (T.mapIso ideal)
  have proj : eulerCharacteristic k q (T.obj B) =
      @eulerCharacteristic k _ C (j ≫ q) _ (E ⊗ (Scheme.Modules.pullback j).obj L) hET :=
    eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion k j q E L
      inferInstance inferInstance inferInstance hT
  exact mid.symm.trans (he.trans (congrArg₂ (· + ·) (first.trans proj) last))

end FanoThreefolds.PanelE.GenusBound.Movable
