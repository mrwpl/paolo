import FanoThreefolds.APIDeformationRelationUnit01
import FanoThreefolds.CubicTransport
import FanoThreefolds.PanelEPointCanonicalPresentation
import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
namespace FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

private theorem fanoMember_of_overIso {X Z : SchemeOverField k}
    (iso : OverIso X Z) (fano : FanoMember Z) : FanoMember X := by
  obtain ⟨e, triangle⟩ := iso
  obtain ⟨projZ, smZ, dimZ, ampleZ⟩ := fano
  obtain ⟨projX, _, dimX⟩ := threefoldGeometryOverIso e X.map Z.map triangle projZ dimZ
  letI : Smooth X.map := by rw [← triangle]; infer_instance
  letI : MMP.Mori.IsVariety k Z.map := projZ.toIsVariety
  letI : SmoothOfRelativeDimension 3 Z.map :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety Z.map 3 dimZ
  letI : Stacks.Ample.IsInvertibleModule Z.obj (canonicalBundle Z.map) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms Z.map 3
  letI := PanelG.threefoldAnticanonicalInvertible Z.map dimZ
  letI := PanelG.threefoldAnticanonicalInvertible X.map dimX
  letI := isInvertible_pullbackObj e.hom (sheafDual (canonicalBundle Z.map))
  exact ⟨projX, inferInstance, dimX, Scheme.Modules.isAmple_of_iso
    (PanelE.pointBase_anticanonicalIso X.map Z.map e triangle)
    (Scheme.Modules.isAmple_pullback_of_isIso e.hom _ ampleZ)⟩

theorem fano_iso_compatibility : FanoIsomorphismCompatibility k :=
  fun _ _ e => ⟨fanoMember_of_overIso (overIso_symm e), fanoMember_of_overIso e⟩

theorem deformation_base_change : BaseChangeComparison k := by
  intro B b D T c g hg
  letI : Smooth D.f := D.smooth
  letI : IsProper D.f := D.proper
  refine ⟨inferInstanceAs (Smooth (pullback.snd D.f g)),
    inferInstanceAs (IsProper (pullback.snd D.f g)), ?_⟩
  intro p hp
  have sq := (IsPullback.of_hasPullback (pullback.snd D.f g) p).paste_horiz
    (IsPullback.of_hasPullback D.f g)
  have iso : OverIso (fiberObject (pullback.snd D.f g) p) (fiberObject D.f (p ≫ g)) :=
    ⟨sq.isoPullback, sq.isoPullback_hom_snd⟩
  have overField : (p ≫ g) ≫ b = 𝟙 _ := by rw [Category.assoc, hg, hp]
  exact ⟨iso, fanoMember_of_overIso iso (D.fano (p ≫ g) overField)⟩

end FanoThreefolds.PanelF.API20261208
