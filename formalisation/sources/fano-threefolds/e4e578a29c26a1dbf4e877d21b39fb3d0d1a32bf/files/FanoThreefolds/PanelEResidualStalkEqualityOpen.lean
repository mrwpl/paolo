module

public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.CartierPart
import all StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.CartierPart

open AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelE

/-- Equality of two nested coherent ideals of a locally Noetherian scheme is
an open condition on their stalks. -/
public theorem isOpen_equalBaseStalks {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (le : I ≤ J) :
    IsOpen {x : X | AlgebraicGeometry.IdealSheafData.stalk I x =
      AlgebraicGeometry.IdealSheafData.stalk J x} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U,hxU,eqIJ⟩ :=
    AlgebraicGeometry.exists_affine_neighborhood_ideal_eq_of_stalk_eq I J x le hx
  refine ⟨U.1,fun y hy => ?_,U.1.isOpen,hxU⟩
  change AlgebraicGeometry.IdealSheafData.stalk I y = AlgebraicGeometry.IdealSheafData.stalk J y
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ I y U hy,
    AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ J y U hy,eqIJ]

end FanoThreefolds.PanelE
