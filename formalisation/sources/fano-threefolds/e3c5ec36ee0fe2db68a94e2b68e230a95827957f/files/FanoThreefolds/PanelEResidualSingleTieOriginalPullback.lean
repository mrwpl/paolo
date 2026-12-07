import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

open AlgebraicGeometry CategoryTheory MMP.Mori

universe u

namespace FanoThreefolds.PanelE

variable {X Y W : Scheme.{u}}
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
  [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]

/-- Compare the restriction of the supplied pullback divisor with the pullback of the
original polarization, using uniqueness of divisorial pullback along the given `f`. -/
theorem singleTie_original_pullback_comparison
    {S : Scheme.{u}} (i : S ⟶ W) (f : W ⟶ Y) (p : Y ⟶ X) (A : X.Modules)
    {D : Divisor Y} {P : Divisor W} (cart : D.IsCartier)
    {safe : ∀ Z : irreducibleComponents W, f (componentGenericPoint W Z) ∉ D.supp}
    (pull : D.IsPullback f safe P) (eD : D.divisorialSheaf ≅ (Scheme.Modules.pullback p).obj A) :
    Nonempty ((Scheme.Modules.pullback i).obj P.divisorialSheaf ≅
      (Scheme.Modules.pullback (i ≫ f ≫ p)).obj A) := by
  obtain ⟨eP⟩ : Nonempty (P.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj D.divisorialSheaf) := by
    rw [← pull.pullback_eq cart]
    exact Divisor.nonempty_divisorialSheaf_pullback_iso cart f safe
  exact ⟨(Scheme.Modules.pullback i).mapIso
      (eP ≪≫ (Scheme.Modules.pullback f).mapIso eD ≪≫ (Scheme.Modules.pullbackComp f p).app A) ≪≫
    (Scheme.Modules.pullbackComp i (f ≫ p)).app A⟩

/-- On the smooth distinguished component, one Cartier divisor represents both restrictions. -/
theorem singleTie_exists_original_restriction
    {k : Type u} [Field k] (E : MMP.Mori.PrimeDivisor W)
    [IsLocallyNoetherian E.idealSheaf.subscheme] [IsNormal E.idealSheaf.subscheme]
    (sE : E.idealSheaf.subscheme ⟶ Spec (.of k)) [IsSmoothVariety k sE]
    (f : W ⟶ Y) (p : Y ⟶ X) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    {D : Divisor Y} {P : Divisor W} (cart : D.IsCartier)
    {safe : ∀ Z : irreducibleComponents W, f (componentGenericPoint W Z) ∉ D.supp}
    (pull : D.IsPullback f safe P) (eD : D.divisorialSheaf ≅ (Scheme.Modules.pullback p).obj A) :
    ∃ U : Divisor E.idealSheaf.subscheme, U.IsCartier ∧
      Nonempty (U.divisorialSheaf ≅ (Scheme.Modules.pullback E.idealSheaf.subschemeι).obj P.divisorialSheaf) ∧
      Nonempty (U.divisorialSheaf ≅ (Scheme.Modules.pullback (E.idealSheaf.subschemeι ≫ f ≫ p)).obj A) := by
  let i := E.idealSheaf.subschemeι
  let r := i ≫ f ≫ p
  letI inv : Stacks.Ample.IsInvertibleModule E.idealSheaf.subscheme ((Scheme.Modules.pullback r).obj A) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback r A
  have dictionary := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sE
  obtain ⟨U, ⟨e⟩⟩ := dictionary.2.2.2.2.1 ((Scheme.Modules.pullback r).obj A) inv
  obtain ⟨upstairs⟩ := singleTie_original_pullback_comparison i f p A cart pull eD
  exact ⟨U, dictionary.1 U, ⟨e ≪≫ upstairs.symm⟩, ⟨e⟩⟩

end FanoThreefolds.PanelE
