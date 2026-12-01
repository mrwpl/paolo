import Negativity.DegreeSemanticZeroSchemeStalk
import Negativity.DegreeSemanticQuotientLength
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FibreStalkBridges

/-!
The two pinned Stacks spellings of an ideal-sheaf stalk agree. Consequently
the actual closed-subsheme stalk is the ambient local quotient by the same
ideal used in the Cartier order computation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem idealSheaf_stalkIdeal_eq_stalk
    {Y : Scheme.{u}} (I : Y.IdealSheafData) (x : Y) :
    I.stalkIdeal x = IdealSheafData.stalk I x := by
  classical
  change (⨆ U : {U : Y.affineOpens // x ∈ U.1.1},
      Ideal.map (Y.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)) =
    ⨆ U : Y.affineOpens, ⨆ hx : x ∈ U.1,
      Ideal.map (Y.presheaf.germ U.1 x hx).hom (I.ideal U)
  apply le_antisymm
  · refine iSup_le fun U => ?_
    exact le_iSup_of_le U.1 (le_iSup_of_le U.2 le_rfl)
  · refine iSup_le fun U => iSup_le fun hx => ?_
    exact le_iSup_of_le ⟨U, hx⟩ le_rfl

/-- The local ring of the actual zero subscheme equals the ambient local ring
modulo the ideal from its sheaf, with no smoothness or normality premise. -/
noncomputable def idealSheaf_subschemeStalkRingEquiv
    {Y : Scheme.{u}} (I : Y.IdealSheafData) (z : I.subscheme) :
    ((Y.presheaf.stalk (I.subschemeι z)) ⧸
        IdealSheafData.stalk I (I.subschemeι z)) ≃+*
      I.subscheme.presheaf.stalk z := by
  rw [← idealSheaf_stalkIdeal_eq_stalk I (I.subschemeι z)]
  exact I.subschemeStalkRingEquiv z

theorem idealSheaf_subschemeStalkLength_eq_ambientQuotientLength
    {Y : Scheme.{u}} (I : Y.IdealSheafData) (z : I.subscheme) :
    Module.length (I.subscheme.presheaf.stalk z)
        (I.subscheme.presheaf.stalk z) =
      Module.length (Y.presheaf.stalk (I.subschemeι z))
        ((Y.presheaf.stalk (I.subschemeι z)) ⧸
          IdealSheafData.stalk I (I.subschemeι z)) := by
  let R := Y.presheaf.stalk (I.subschemeι z)
  let J := IdealSheafData.stalk I (I.subschemeι z)
  calc
    Module.length (I.subscheme.presheaf.stalk z)
        (I.subscheme.presheaf.stalk z) =
      Module.length (R ⧸ J) (R ⧸ J) :=
        (ringEquiv_length_self_eq
          (idealSheaf_subschemeStalkRingEquiv I z)).symm
    _ = Module.length R (R ⧸ J) :=
      (quotient_self_length_eq_ambient_length R J).symm

end Negativity
