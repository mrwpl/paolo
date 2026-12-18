import FanoThreefolds.NativeGenusTwelveConstructionGeometry
import FanoThreefolds.NativeGenusTwelveConstructionReferenceCanonical
import FanoThreefolds.APIPicardComparisonProof
import FanoThreefolds.ClaudeDeformationInvariantsProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut
open FanoThreefolds.PanelE.GenusTen.Adjoint (twistHom twistHom_apply)
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208
universe u
namespace FanoThreefolds.PanelE.GenusTwelve
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible cutBaseInvertible
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- In an infinite cyclic group a class with greatest positive divisor one
is a generator, independently of the chosen orientation of the group. -/
theorem surjective_of_index_one {P : Type*} [AddCommGroup P] (e : P ≃+ ℤ) (g : ℤ →+ P)
    (index : ∀ n : ℤ, 0 < n → ∀ x : P, g 1 = n • x → n ≤ 1) :
    Function.Surjective g := by
  have multiple (n t : ℤ) (h : e (g 1) = n * t) (pos : 0 < n) : n ≤ 1 := by
    apply index n pos (e.symm t)
    apply e.injective
    rw [map_zsmul,AddEquiv.apply_symm_apply,zsmul_eq_mul,Int.cast_id,h]
  have nz : e (g 1) ≠ 0 := by
    intro h
    have bad := multiple 2 0 (by rw [h,mul_zero]) (by decide)
    omega
  have alt : e (g 1) = 1 ∨ e (g 1) = -1 := by
    rcases lt_or_gt_of_ne nz with lo | hi
    · have bound := multiple (-e (g 1)) (-1) (by ring) (by omega)
      omega
    · have bound := multiple (e (g 1)) 1 (by ring) hi
      omega
  have val (n : ℤ) : e (g n) = n * e (g 1) := by
    have h : g n = n • g 1 := by rw [← map_zsmul]; simp
    rw [h,map_zsmul,zsmul_eq_mul,Int.cast_id]
  intro x
  rcases alt with h | h
  · exact ⟨e x,e.injective (by rw [val,h,mul_one])⟩
  · exact ⟨-e x,e.injective (by rw [val,h]; ring)⟩

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

namespace Reference

abbrev object : SchemeOverField k := ⟨member k,structureMap k⟩

theorem model : ModelConclusion (structureMap k) (inclusion k) := by
  letI := integral k
  letI := smooth_three k
  have sm : Smooth (structureMap k) := SmoothOfRelativeDimension.smooth 3 (structureMap k)
  obtain ⟨can⟩ := canonical k
  exact model_of_geometry (inclusion k) sm
    (dimension k) can (twist_surjective k) (degree k)

theorem invariants : FanoMember (object k) ∧ HasPicardNumber (object k) 1 ∧
    HasExactIndex (object k) 1 ∧ HasAnticanonicalVolume (object k) 22 := by
  obtain ⟨v,sm,_,dim,_,_,_,_,_,_,_,amp,_,vol,_,_,_,rho,idx⟩ := model k
  refine ⟨⟨v,sm,dim,amp⟩,⟨v,rho⟩,?_,⟨v,sm,dim,vol⟩⟩
  obtain ⟨⟨pos,c,hc⟩,greatest⟩ := idx
  refine ⟨⟨pos,v,sm,dim,c,hc⟩,?_⟩
  rintro n ⟨hn,_,_,_,L,hL⟩
  exact greatest ⟨hn,L,hL⟩

end Reference

variable {k} {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

abbrev embeddedObject : SchemeOverField k := ⟨X,j ≫ projToSpecCoeff k orderedDimension⟩

/-- Transfer the numerical and integral Picard assertions via an actual
original-field family. The canonical comparison identifies the transferred
intrinsic class with the given Plücker bundle on the supplied source. -/
theorem model_of_link (dim : topologicalKrullDim X = 3)
    (can : canonicalBundle (j ≫ projToSpecCoeff k orderedDimension) ≅ cutTwist j (-1))
    (link : FamilyLink (Reference.object k) (embeddedObject j)) :
    ModelConclusion (j ≫ projToSpecCoeff k orderedDimension) j := by
  let s := j ≫ projToSpecCoeff k orderedDimension
  let A := sheafDual (canonicalBundle s)
  let H := cutTwist j 1
  obtain ⟨fano,rho,idx,vol⟩ := Reference.invariants k
  have rel : DeformationEquivalent (Reference.object k) (embeddedObject j) :=
    Relation.ReflTransGen.single (Or.inr link)
  obtain ⟨fx,hr,_,hi,hv,_⟩ :=
    deformationInvariantsStatement_proved k (Reference.object k) (embeddedObject j) fano rel
  obtain ⟨v,sm,_,amp⟩ := fx
  letI : IsProjectiveVariety k s := v
  letI : Smooth s := sm
  letI : IsIntegral X := v.toIsVariety.toIsIntegral
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨_,rhoX⟩ := (hr 1).mp rho
  have index := (hi 1).mp idx
  obtain ⟨_,_,_,cube⟩ := (hv 22).mp vol
  obtain ⟨⟨e⟩,_,_⟩ := PanelG.API20261208.picardComparisonStatement_proved k X s dim amp rhoX
  let anti : A ≅ H := anti_of_canonical j can
  let ha := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2
    (PanelG.threefoldAnticanonicalInvertible s dim)
  let hh := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 (cutTwistInvertible j 1)
  have cls : X.picardClass A ha = twistHom j 1 :=
    ((X.picardClass_eq_iff A H ha hh).2 ⟨anti⟩).trans (twistHom_apply j 1).symm
  have sur : Function.Surjective (twistHom j) := by
    apply surjective_of_index_one e
    intro n hn x hx
    exact index.2 ⟨hn,v,sm,dim,x,cls.trans hx⟩
  refine model_of_geometry j sm dim can sur ?_
  exact (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dim.le (fun _ => H)
    (fun _ => A) (fun _ => ⟨anti.symm⟩)).trans cube

end
end FanoThreefolds.PanelE.GenusTwelve
