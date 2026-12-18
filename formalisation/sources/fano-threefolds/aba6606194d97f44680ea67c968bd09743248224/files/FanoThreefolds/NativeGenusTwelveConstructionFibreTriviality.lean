import FanoThreefolds.NativeGenusTwelveConstructionFibreSections
import FanoThreefolds.NativeGenusTwelveConstructionFibreIntegral

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass
  isInvertible_iff_algebraicGeometry)
open FanoThreefolds.PanelF.API20261208 FanoThreefolds.PanelF.Claude20261208
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Family
noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Y S : Scheme.{u}} [IrreducibleSpace S] {f : Y ⟶ S}
    [SmoothOfRelativeDimension 3 f] [IsProper f] [GeometricallyConnected f]
    {p q : Spec (.of k) ⟶ S} {A : SchemeOverField k} {a : A.obj ⟶ Y}
    {X : Scheme.{u}} {s : X ⟶ Spec (.of k)} {b : X ⟶ Y}

theorem effective_of_trivial (sq : IsPullback a A.map f p) (fano : FanoMember A)
    (other : IsPullback b s f q) (x : Y.picardGroup) (zero : pullbackPicardHom a x = 0) :
    ∃ (F : X.Modules) (hF : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf F),
      pullbackPicardHom b x = X.picardClass F hF ∧ ∃ v : Γ(F,⊤), v ≠ 0 := by
  obtain ⟨L,hL,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf x
  have inv {Z : Scheme.{u}} (i : Z ⟶ Y) : Stacks.SheafOfModules.IsInvertible Z.presheaf
      Z.ringCatIsSheaf ((Scheme.Modules.pullback i).obj L) :=
    Stacks.RingedSpace.modulePullback_isInvertible_of i.toLRSHom.toShHom L hL
  have ref : A.obj.picardClass _ (inv a) = 0 :=
    (pullbackPicardHom_picardClass a L hL).symm.trans zero
  obtain ⟨e⟩ := (A.obj.picardClass_eq_zero_iff _ (inv a)).1 ref
  let y := IsLocalRing.closedPoint k
  have pos := positive_fibreBetti (A := A) sq fano L hL e (q y)
  letI := SmoothOfRelativeDimension.smooth 3 f
  let ff := isFlatFamily_of_isInvertible₃₆ f (finitePresentation_of_isProper₃₆ f) L hL
  have rank : 0 < Module.finrank k
      (cohomologyOverField k s ((Scheme.Modules.pullback b).obj L) 0) :=
    pos.trans_eq (fibreBetti_fieldPoint₃₆ ff q s b other 0 y)
  rw [← finrank_globalSectionsOverField] at rank
  letI := Module.nontrivial_of_finrank_pos rank
  obtain ⟨v,hv⟩ := exists_ne (0 : globalSectionsOverField k s ((Scheme.Modules.pullback b).obj L))
  exact ⟨_,inv b,pullbackPicardHom_picardClass b L hL,v,hv⟩

/-- A class trivial at the marked Fano fibre stays trivial on every
polarized fibre. No prior Fano property of the second fibre is used. -/
theorem triviality (sq : IsPullback a A.map f p) (fano : FanoMember A)
    (other : IsPullback b s f q) [IsProper s] {H : X.Modules}
    [Stacks.Ample.IsInvertibleModule X H] (amp : Scheme.Modules.IsAmple X H)
    (x : Y.picardGroup) (zero : pullbackPicardHom a x = 0) : pullbackPicardHom b x = 0 := by
  obtain ⟨int,_,dim⟩ := integral_fibre other
  letI := int
  obtain ⟨L,hL,l,v,hv⟩ := effective_of_trivial (A := A) sq fano other x zero
  obtain ⟨M,hM,m,w,hw⟩ := effective_of_trivial (A := A) sq fano other (-x)
    (by rw [map_neg,zero,neg_zero])
  letI := (isInvertible_iff_algebraicGeometry _ _ L).1 hL
  letI := (isInvertible_iff_algebraicGeometry _ _ M).1 hM
  have inv : X.picardClass L hL + X.picardClass M hM = 0 := by
    rw [← l,← m,map_neg,add_neg_cancel]
  exact l.trans (picardClass_eq_zero_of_sections₃₅ s dim amp inv v hv w hw)

end
end FanoThreefolds.PanelE.GenusTwelve.Family
