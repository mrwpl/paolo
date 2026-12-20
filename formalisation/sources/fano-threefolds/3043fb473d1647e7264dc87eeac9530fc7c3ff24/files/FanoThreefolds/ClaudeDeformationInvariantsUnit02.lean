import FanoThreefolds.ClaudeDeformationInvariantsUnit01
import FanoThreefolds.CubicTransport
import FanoThreefolds.PanelEPointCanonicalPresentation

/-!
# Unit 02: the anticanonical volume is invariant under over-field isomorphism

Actual proof: the intrinsic anticanonical sheaf of `X` is identified with the pullback of that of
`Z` (`PanelE.pointBase_anticanonicalIso`), and intersection numbers are invariant under an
isomorphism over `k` (`AlgebraicGeometry.intersectionNumber_pullback_of_isIso`, Stacks 0BET).
-/

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

theorem hasAnticanonicalVolume_of_overIso {X Z : SchemeOverField k} (iso : OverIso X Z)
    {vol : ℤ} (hZ : HasAnticanonicalVolume Z vol) : HasAnticanonicalVolume X vol := by
  obtain ⟨e, tri⟩ := iso
  obtain ⟨projZ, smZ, dimZ, hvol⟩ := hZ
  obtain ⟨projX, intX, dimX⟩ := threefoldGeometryOverIso e X.map Z.map tri projZ dimZ
  letI := projZ
  letI := projX
  letI := smZ
  letI : Smooth X.map := by rw [← tri]; infer_instance
  letI : MMP.Mori.IsVariety k Z.map := projZ.toIsVariety
  letI : SmoothOfRelativeDimension 3 Z.map :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety Z.map 3 dimZ
  letI : Stacks.Ample.IsInvertibleModule Z.obj (canonicalBundle Z.map) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms Z.map 3
  letI invZ := PanelG.threefoldAnticanonicalInvertible Z.map dimZ
  letI invX := PanelG.threefoldAnticanonicalInvertible X.map dimX
  letI := isInvertible_pullbackObj e.hom (sheafDual (canonicalBundle Z.map))
  refine ⟨projX, inferInstance, dimX, ?_⟩
  have swap := intersectionNumber_eq_of_forall_iso k X.map (𝟙 X.obj) 3 dimX.le
    (fun _ => sheafDual (canonicalBundle X.map))
    (fun _ => (Scheme.Modules.pullback e.hom).obj (sheafDual (canonicalBundle Z.map)))
    (fun _ => ⟨(PanelE.pointBase_anticanonicalIso X.map Z.map e tri).symm⟩)
  have pull := intersectionNumber_pullback_of_isIso k X.map Z.map e.hom tri 3 dimX dimZ.le
    (fun _ => sheafDual (canonicalBundle Z.map))
  exact swap.trans (pull.trans hvol)

theorem hasAnticanonicalVolume_iff_of_overIso {X Z : SchemeOverField k} (iso : OverIso X Z)
    (vol : ℤ) : HasAnticanonicalVolume X vol ↔ HasAnticanonicalVolume Z vol :=
  ⟨fun hX => hasAnticanonicalVolume_of_overIso (overIso_symm iso) hX,
    fun hZ => hasAnticanonicalVolume_of_overIso iso hZ⟩

end FanoThreefolds.PanelF.Claude20261208
