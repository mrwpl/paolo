module

public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import MMP.AlgebraicGeometry.Vanishing.LcCentreUnionExtension

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MMP.Mori

namespace FanoThreefolds.PanelE.LcCentre

/-- Original sections surject onto the sections of the Cartier line on this reduced centre. -/
theorem restriction_on_one_centre
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (s : X ⟶ Spec (.of ℂ)) (proj : IsProjectiveMorphism s)
    {n : ℕ} {K M : Divisor X} {B : QDivisor X} (lc : IsLcPair s n K B)
    (eff : B.IsEffective) (cart : M.IsCartier)
    (amp : (Divisor.toQDivisor M - (Divisor.toQDivisor K + B)).IsAmple)
    (w : DivisorOver ℂ s) (hw : IsDiscrepancy s n K B w (-1)) :
    let Z : Closeds X := ⟨(w.center : Set X), w.center.isClosed⟩
    let I := Scheme.IdealSheafData.vanishingIdeal Z
    Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
      M.divisorialSheaf).val.app (op ⊤)) := by
  classical
  let W := w.center
  let Z : Closeds X := ⟨(W : Set X), W.isClosed⟩
  have member : ∀ T ∈ ({W} : Set (IrreducibleCloseds X)),
      ∃ e : DivisorOver ℂ s, e.center = T ∧ IsDiscrepancy s n K B e (-1) := by
    intro T hT
    obtain rfl := Set.mem_singleton_iff.mp hT
    exact ⟨w, rfl, hw⟩
  have cover : (Z : Set X) = ⋃ T ∈ ({W} : Set (IrreducibleCloseds X)), (T : Set X) := by
    simp [Z]
  exact (MMP.Mori.isZero_Hgroup_kernel_unit_and_surjective_of_isAmple_sub s proj lc eff
    Z {W} member cover cart amp).2.2

end FanoThreefolds.PanelE.LcCentre
