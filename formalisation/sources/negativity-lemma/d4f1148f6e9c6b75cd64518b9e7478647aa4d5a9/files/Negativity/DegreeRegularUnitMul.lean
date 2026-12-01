import Negativity.DegreeLocalUnitSpread

/-! Actual regular-unit germs are closed under multiplication. This
supplies the product regularity needed for comparing two pulled Cartier
Čech cocycles. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem IsRegularUnitAt.mul
    {Y : Scheme.{u}} [IsIntegral Y]
    {h j : Y.functionField} {x : Y}
    (hh : IsRegularUnitAt h x) (hj : IsRegularUnitAt j x) :
    IsRegularUnitAt (h * j) x := by
  obtain ⟨U, hxU, a, ha, heqa⟩ := hh
  obtain ⟨V, hxV, b, hb, heqb⟩ := hj
  letI : Nonempty U := ⟨⟨x, hxU⟩⟩
  letI : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hga : IsUnit (Y.presheaf.germ U x hxU a) :=
    ha.map (Y.presheaf.germ U x hxU).hom
  have hgb : IsUnit (Y.presheaf.germ V x hxV b) :=
    hb.map (Y.presheaf.germ V x hxV).hom
  let va : (Y.presheaf.stalk x)ˣ := hga.unit
  let vb : (Y.presheaf.stalk x)ˣ := hgb.unit
  have hva : algebraMap (Y.presheaf.stalk x) Y.functionField va = h := by
    rw [hga.unit_spec, Y.algebraMap_germ_eq_germToFunctionField hxU a]
    exact heqa
  have hvb : algebraMap (Y.presheaf.stalk x) Y.functionField vb = j := by
    rw [hgb.unit_spec, Y.algebraMap_germ_eq_germToFunctionField hxV b]
    exact heqb
  apply isRegularUnitAt_of_stalkUnit Y (va * vb)
  simp only [Units.val_mul, map_mul, hva, hvb]

end Negativity
