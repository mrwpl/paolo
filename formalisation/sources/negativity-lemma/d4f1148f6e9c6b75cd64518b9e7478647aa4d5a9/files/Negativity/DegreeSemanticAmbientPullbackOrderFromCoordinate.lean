import StacksFrontier.AlgebraicGeometry.Divisors.OrderOfVanishingMeromorphic
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TensorSection
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSectionExistence

/-! A concrete generic-stalk coordinate computes the Stacks order of
vanishing of the associated regular meromorphic section. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Stacks.Divisors

namespace Negativity

universe u

theorem orderOfVanishingMeromorphic_eq_ord_of_genericCoordinate
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (N : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N]
    [N.IsQuasicoherent]
    (v : N.presheaf.stalk (genericPoint C))
    (hv : Function.Injective fun r : C.presheaf.stalk (genericPoint C) => r • v)
    (Z : AlgebraicGeometry.PrimeDivisor C)
    (m : N.presheaf.stalk Z.genericPoint) (hm : IsStalkBasis N Z.genericPoint m)
    (a : C.functionField) (ha : v = a • toGenericStalk N Z.genericPoint m) :
    orderOfVanishingMeromorphic C N
      (meromorphicSectionOfConstantGenericStalk C N v)
      (isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk C N hv) Z =
      C.ord a Z.genericPoint := by
  let s := meromorphicSectionOfConstantGenericStalk C N v
  let hs := isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk C N hv
  have hcoord :
      (meromorphicSectionSheafIsoConstant C N).val.hom.val.app (op (⊤ : C.Opens))
        (s.val (op ⊤)) =
        constantGenericStalkModuleSection C N ⊤
          (a • toGenericStalk N Z.genericPoint m) := by
    exact (meromorphicSectionSheafIsoConstant_meromorphicSectionOfConstantGenericStalk
      C N v).trans (congrArg (constantGenericStalkModuleSection C N ⊤) ha)
  exact (orderOfVanishingMeromorphicData C N s hs Z).property.2 m
    ((Submodule.span_singleton_eq_top_iff _ m).2 hm.surjective) a hcoord

end Negativity
