import FanoThreefolds.NativeGenusBoundExceptionalProduct
import FanoThreefolds.NativeGenusBoundNormalSection
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
import StacksFrontier.AlgebraicGeometry.Conormal.DegreeOne
import StacksFrontier.AlgebraicGeometry.ConormalSourceTransport.Basic
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Extension

/-! Transport a frame on the supplied immersion to its image subscheme
and identify both maps out of the exceptional divisor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Conormal.AffineCotangent.SourceTransport

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericNormal

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {T X Y : Scheme.{u}}

private noncomputable def pair_free (T : Scheme.{u}) :
    (functions T ⊞ functions T) ≅
      (SheafOfModules.free (R := T.ringCatSheaf) (ULift.{u} (Fin 2)) : T.Modules) := by
  let U := PUnit.{u+1}
  let e : (SheafOfModules.free (R := T.ringCatSheaf) U : T.Modules) ≅ functions T :=
    Stacks.SheafOfModules.Site.freePUnitIso
  let index : (U ⊕ U) ≃ ULift.{u} (Fin 2) := Fintype.equivOfCardEq (by simp [U])
  exact Scheme.Modules.biprodIsoOfIsos e.symm e.symm
      (Scheme.Modules.biprodFreeIsoFreeSum (Y := T) U U) ≪≫
    (SheafOfModules.freeFunctor (R := T.ringCatSheaf)).mapIso (Equiv.toIso index)

private noncomputable def conormal_transport (f : T ⟶ Y) [IsClosedImmersion f]
    (e : X ≅ T) (i : X ⟶ Y) [IsClosedImmersion i] (comm : e.hom ≫ f = i) :
    Stacks.Conormal.conormalSheafDegreeOne i ≅ (Scheme.Modules.pullback e.hom).obj (bundle f) :=
  (Stacks.Conormal.conormalDegreeOneIso i).symm ≪≫
    (Stacks.Immersion.conormalSheafSelfIso i).symm ≪≫
    modulePullbackIdealSheafIsoOfIsoSourceOfCompEq e f i comm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso (Stacks.Immersion.conormalSheafSelfIso f)

theorem centre_frame (f : T ⟶ Y) [IsClosedImmersion f]
    (fr : bundle f ≅ functions T ⊞ functions T) :
    Nonempty (Stacks.Conormal.conormalSheafDegreeOne f.ker.subschemeι ≅
      SheafOfModules.free (R := f.ker.subscheme.ringCatSheaf) (ULift.{u} (Fin 2))) := by
  let e : f.ker.subscheme ≅ T := (asIso f.toImage).symm
  have comm : e.hom ≫ f = f.ker.subschemeι :=
    (asIso f.toImage).inv_comp_eq.mpr f.toImage_imageι.symm
  exact ⟨conormal_transport f e f.ker.subschemeι comm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso (fr ≪≫ pair_free T) ≪≫
    Scheme.Modules.pullbackFreeIso e.hom _⟩

theorem framed_exceptional_line_family (s : Y ⟶ Spec (.of k)) [Smooth s]
    (f : T ⟶ Y) [IsClosedImmersion f] [Smooth (f ≫ s)]
    (fr : bundle f ≅ functions T ⊞ functions T) :
    ∃ (p : (exceptionalIdeal f.ker).subscheme ⟶ T)
      (r : (exceptionalIdeal f.ker).subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)),
      IsPullback (exceptionalIdeal f.ker).subschemeι p (blowUpToBase f.ker) f ∧
      IsPullback p r (f ≫ s) (projToSpecCoeff k 1) ∧
      Nonempty ((Scheme.Modules.pullback (exceptionalIdeal f.ker).subschemeι).obj
          (exceptionalIdealModule f.ker) ≅ (Scheme.Modules.pullback r).obj
            (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 1) 1)) := by
  let e : f.ker.subscheme ≅ T := (asIso f.toImage).symm
  have comm : e.hom ≫ f = f.ker.subschemeι :=
    (asIso f.toImage).inv_comp_eq.mpr f.toImage_imageι.symm
  have comp : e.hom ≫ f ≫ s = f.ker.subschemeι ≫ s := by rw [← Category.assoc,comm]
  letI : Smooth (f.ker.subschemeι ≫ s) := comp ▸
    (inferInstance : Smooth (e.hom ≫ f ≫ s))
  obtain ⟨frame⟩ := centre_frame f fr
  obtain ⟨r, sq, tw⟩ := exceptional_product s f.ker 1 frame
  let p := exceptionalSubschemeMap f.ker ≫ e.hom
  refine ⟨p,r,?_,?_,tw⟩
  · refine (isPullback_exceptionalDivisor_toCentre f.ker).of_iso
      (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) ?_ (by simp) ?_
    · exact (Category.id_comp p).symm
    · rw [Iso.refl_hom,Category.comp_id]
      exact comm.symm
  · refine sq.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp [p]) (by simp) ?_ (by simp)
    rw [Iso.refl_hom,Category.comp_id]
    exact comp.symm

end FanoThreefolds.PanelE.GenusBound.Conic
