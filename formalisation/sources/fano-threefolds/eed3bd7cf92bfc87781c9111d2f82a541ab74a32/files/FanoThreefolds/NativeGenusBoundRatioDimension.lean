import FanoThreefolds.NativeGenusBoundConicFlag
import FanoThreefolds.NativeGenusBoundRatioChain
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.TwistSectionsAreForms

/-! Every subsystem of dimension at least five has a three-dimensional
rational image. The denominator may be any nonzero member of the system. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial Module
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open GenericLine GenericConic Conic LowGenus Projection

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k : Type u} [Field k] {Y : Scheme.{u}} {m n : ℕ}
    {V : Type v} [AddCommGroup V] [Module k V] {ι : Type w}

section Coordinates
variable (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (a : Fin (m+1))

def forms : letI := chartAlgebra j a; One k m →ₗ[k] chart j a := by
  letI := chartAlgebra j a
  exact (aeval (coordRatio j a)).toLinearMap.comp (polyGrading k m 1).subtype

theorem forms_apply (L : One k m) :
    forms j a L = normalized j a L.val := evaluate_ratios j a L.val

def ratios (f : V →ₗ[k] One k m) (u : V) :
    letI := chartAlgebra j a
    V →ₗ[k] Localization.Away (normalized j a (f u).val) := by
  letI := chartAlgebra j a
  exact (divide k (normalized j a (f u).val)).comp ((forms j a).comp f)

theorem ratios_apply (f : V →ₗ[k] One k m) (u x : V) :
    letI := chartAlgebra j a
    ratios j a f u x = divide k (normalized j a (f u).val) (normalized j a (f x).val) := by
  letI := chartAlgebra j a
  exact congrArg (divide k (normalized j a (f u).val)) (forms_apply j a (f x))

theorem ratios_self (f : V →ₗ[k] One k m) (u : V) :
    ratios j a f u u = 1 := by
  letI := chartAlgebra j a
  exact (ratios_apply j a f u u).trans (divide_self (k:=k) _)

theorem lift_subsystem (s : Y ⟶ Spec (.of k)) (comp : CompletePolarization s j)
    (e : cutTwist j 1 ≅ sheafDual (canonicalBundle s))
    (R : V →ₗ[k] globalSectionsOverField k s (sheafDual (canonicalBundle s)))
    (inj : Function.Injective R) :
    ∃ f : V →ₗ[k] One k m, Function.Injective f ∧
      ∀ x, e.hom.app ⊤ (restrictForms j 1 (f x)) = R x := by
  obtain ⟨face,_,full⟩ := comp
  subst s
  let q := j ≫ projToSpecCoeff k m
  let H := sheafDual (canonicalBundle q)
  let T := (globalSectionsOverFieldMap k q e.hom).hom
  have iso : Function.Bijective T := by
    refine ⟨fun _ _ h => Scheme.Modules.hom_app_injective e (op ⊤) h,?_⟩
    intro y
    exact ⟨e.inv.val.app (op ⊤) y,
      congrArg (fun g : H ⟶ H => g.val.app (op ⊤) y) e.inv_hom_id⟩
  have bij : Function.Bijective (restrictForms j 1) :=
    full.comp (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection (A:=k) m 1)
  let E := LinearEquiv.ofBijective (T.comp (restrictForms j 1)) (iso.comp bij)
  exact ⟨E.symm.toLinearMap.comp R,E.symm.injective.comp inj,fun x => E.apply_symm_apply (R x)⟩

variable [IsClosedImmersion j] [IsIntegral Y] [Nonempty (subschemeChart j a)]

theorem forms_injective (s : Y ⟶ Spec (.of k)) (comp : CompletePolarization s j) :
    Function.Injective (forms j a) := by
  rw [injective_iff_map_eq_zero]
  intro L zero
  rw [forms_apply] at zero
  exact linear_zero_of_mem_genericPrime j comp.2.2.1 L ((normalized_zero_iff j a 1 L).mp zero)

theorem ratios_injective (s : Y ⟶ Spec (.of k)) (comp : CompletePolarization s j)
    (f : V →ₗ[k] One k m) (inj : Function.Injective f) (u : V) (ne : u ≠ 0) :
    Function.Injective (ratios j a f u) := by
  letI := chartAlgebra j a
  have mono := forms_injective j a s comp
  have nz : normalized j a (f u).val ≠ 0 :=
    (forms_apply j a (f u)).symm.trans_ne
      ((map_ne_zero_iff (forms j a) mono).mpr ((map_ne_zero_iff f inj).mpr ne))
  exact (divide_injective (k:=k) nz).comp (mono.comp inj)

end Coordinates

private theorem companion (f : V →ₗ[k] One k m) (inj : Function.Injective f)
    (rank : 2 ≤ finrank k V) (u : V) (ne : u ≠ 0) :
    ∃ w, f w ∉ Submodule.span k {f u} := by
  letI : Module.Finite k (One k m) := Module.Finite.of_basis (variableBasis k m)
  by_contra! bad
  have bound : LinearMap.range f ≤ Submodule.span k {f u} := by
    rintro _ ⟨w,rfl⟩
    exact bad w
  have small := Submodule.finrank_mono bound
  rw [LinearMap.finrank_range_of_inj inj,finrank_span_singleton ((map_ne_zero_iff f inj).mpr ne)] at small
  omega

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 650000 in
/-- The flag of the primitive divisor, the conic, and its marked point
stays strict on the algebra of ratios. -/
theorem dimension (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+7)) (f : V →ₗ[k] One k (n+6))
    (inj : Function.Injective f) (rank : 5 ≤ finrank k V) (u : V) (ne : u ≠ 0)
    (b : Basis ι k V) :
    letI := chartAlgebra j a
    3 ≤ ringKrullDim (Algebra.adjoin k (Set.range (fun i => ratios j a f u (b i)))) := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  let d := normalized j a (f u).val
  let B := Algebra.adjoin k (Set.range (fun i => ratios j a f u (b i)))
  have enters (r : V) : divide k d (normalized j a (f r).val) ∈ B := by
    have h : ratios j a f u r ∈ B := in_basis_algebra b (ratios j a f u) r
    rw [ratios_apply] at h
    exact h
  have live : f u ≠ 0 := (map_ne_zero_iff f inj).mpr ne
  obtain ⟨w,off⟩ := companion f inj (by omega) u ne
  obtain ⟨ρ,x,y,z,_,_,_,xa,acts,_,onY,first,miss,_⟩ :=
    avoiding_conic s dim v large j comp a (f u) (f w) live off 1 one_ne_zero
  let m := RingHom.ker ρ
  letI : m.IsPrime := RingHom.ker_isPrime ρ
  have marked (L : One k (n+6)) : ρ (normalized j a L.val) = valueAt x L := by
    rw [← evaluate_ratios,comp_aeval_apply,funext acts] <;> rfl
  have away : d ∉ m := fun h => first ((marked (f u)).symm.trans (RingHom.mem_ker.mp h))
  obtain ⟨p,prime,le,test⟩ := conic_prime j a x y z xa onY ρ acts
  letI : p.IsPrime := prime
  obtain ⟨r,t,nr,ind,vr,vt⟩ := two_vanishing x y z f inj rank
  have hr := (test 1 (f r)).mpr vr
  have ht := (test 1 (f t)).mpr vt
  let q := Ideal.span {normalized j a (f r).val}
  obtain ⟨pri,outside⟩ := chart_prime s dim v j comp a (f r) nr p hr
  letI : q.IsPrime := pri
  have sub : q ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr)
  obtain ⟨c,zero,nonzero⟩ := mark_difference x y z (f u) (f w) first miss
  let l := w - c • u
  have eq : f l = f w - c • f u := by unfold l; rw [map_sub,map_smul]
  have mm : normalized j a (f l).val ∈ m :=
    RingHom.mem_ker.mpr ((marked _).trans ((congrArg (valueAt x) eq).trans zero))
  have np : normalized j a (f l).val ∉ p := by
    intro h
    have dead := (test 1 (f l)).mp h
    rw [eq] at dead
    exact nonzero dead
  have nz : normalized j a (f r).val ≠ 0 := fun h =>
    nr (linear_zero_of_mem_genericPrime j comp.2.2.1 (f r) ((normalized_zero_iff j a 1 (f r)).mp h))
  exact dimension_of_chain d B q p m sub le away _ _ _ (enters r) (enters t) (enters l)
    (Ideal.mem_span_singleton_self _) nz ht (outside (f t) ind) mm np

/-- The same statement starting with any subsystem of the actual
anticanonical sheaf and keeping its precise identification by pullback. -/
theorem section_dimension (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+7))
    (e : cutTwist j 1 ≅ sheafDual (canonicalBundle s))
    (R : V →ₗ[k] globalSectionsOverField k s (sheafDual (canonicalBundle s)))
    (inj : Function.Injective R) (rank : 5 ≤ finrank k V) (u : V) (ne : u ≠ 0) (b : Basis ι k V) :
    letI := chartAlgebra j a
    ∃ f : V →ₗ[k] One k (n+6), Function.Injective f ∧
      (∀ x, e.hom.app ⊤ (restrictForms j 1 (f x)) = R x) ∧
      3 ≤ ringKrullDim (Algebra.adjoin k (Set.range (fun i => ratios j a f u (b i)))) := by
  letI := chartAlgebra j a
  obtain ⟨f,hf,eq⟩ := lift_subsystem j s comp e R inj
  exact ⟨f,hf,eq,dimension s dim v large j comp a f hf rank u ne b⟩

end
end FanoThreefolds.PanelE.GenusBound.Ratio
