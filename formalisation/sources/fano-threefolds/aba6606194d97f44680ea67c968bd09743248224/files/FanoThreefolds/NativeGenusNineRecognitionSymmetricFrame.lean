import FanoThreefolds.NativeGenusNineRecognitionSymmetric
import FanoThreefolds.NativeGenusNineRecognitionQuadraticTransfer

open Module MvPolynomial
open FanoThreefolds.PanelB.LinearSection
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusBound.Products

variable {k : Type u} [Field k]

theorem sq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Vec R) :
    (fun i => f (sq v i)) = sq (fun i => f (v i)) := by
  funext i
  fin_cases i <;> simp [sq]

theorem sq_total (a : Six k) (h : ∀ v : Vec k, ∑ i, a i * sq v i = 0) : a = 0 := by
  have h0 : a 0 = 0 := by simpa [sq,Fin.sum_univ_succ] using h ![1,0,0]
  have h3 : a 3 = 0 := by simpa [sq,Fin.sum_univ_succ] using h ![0,1,0]
  have h5 : a 5 = 0 := by simpa [sq,Fin.sum_univ_succ] using h ![0,0,1]
  funext i
  change a i = 0
  fin_cases i
  · exact h0
  · simpa [sq,Fin.sum_univ_succ,h0,h3] using h ![1,1,0]
  · simpa [sq,Fin.sum_univ_succ,h0,h5] using h ![1,0,1]
  · exact h3
  · simpa [sq,Fin.sum_univ_succ,h3,h5] using h ![0,1,1]
  · exact h5

theorem cof_total (a : Six k) (h : ∀ v : Six k, ∑ i, a i * cof v i = 0) : a = 0 := by
  have h0 : a 0 = 0 := by simpa [cof,Fin.sum_univ_succ] using h ![0,0,0,1,0,1]
  have h3 : a 3 = 0 := by simpa [cof,Fin.sum_univ_succ] using h ![1,0,0,0,0,1]
  have h5 : a 5 = 0 := by simpa [cof,Fin.sum_univ_succ] using h ![1,0,0,1,0,0]
  funext i
  change a i = 0
  fin_cases i
  · exact h0
  · simpa [cof,Fin.sum_univ_succ,h5] using h ![0,1,0,0,0,1]
  · simpa [cof,Fin.sum_univ_succ,h3] using h ![0,0,1,1,0,0]
  · exact h3
  · simpa [cof,Fin.sum_univ_succ,h0] using h ![1,0,0,0,1,0]
  · exact h5

theorem sq_independent (a : Six k)
    (h : ∑ i, a i • sq (MvPolynomial.X : Vec (MvPolynomial (Fin 3) k)) i = 0) : a = 0 := by
  apply sq_total
  intro v
  have hh := congrArg (aeval v) h
  rw [map_sum,map_zero] at hh
  have ev (i : Fin 6) : aeval v (sq (MvPolynomial.X : Vec (MvPolynomial (Fin 3) k)) i) =
      sq v i := by
    fin_cases i <;> simp [sq,aeval_X]
  simp only [map_smul,ev,smul_eq_mul] at hh
  exact hh

abbrev Seven (k : Type u) [Field k] := One k 6

theorem seven_dim (k : Type u) [Field k] : finrank k (Seven k) = 7 := by
  exact (finrank_eq_card_basis (variableBasis k 6)).trans (Fintype.card_fin 7)

structure Frame (r : Seven k →ₗ[k] PlaneForms k 2) where
  y : Six (Seven k)
  z : Seven k
  read_y : ∀ i, (r (y i)).val = sq MvPolynomial.X i
  read_z : r z = 0
  nz : z ≠ 0

theorem frame_exists (r : Seven k →ₗ[k] PlaneForms k 2) (onto : Function.Surjective r) :
    Nonempty (Frame r) := by
  have h (i : Fin 6) : IsHomogeneous (sq (MvPolynomial.X : Vec (MvPolynomial (Fin 3) k)) i) 2 := by
    fin_cases i <;> exact (isHomogeneous_X k _).mul (isHomogeneous_X k _)
  choose y hy using fun i => onto ⟨_,h i⟩
  have hn : ¬Function.Injective r := by
    intro inj
    have d : finrank k (PlaneForms k 2) = 6 := by
      rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
    letI : Module.Finite k (PlaneForms k 2) := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) k 2)
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [seven_dim,d] at le
    omega
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨z,hz,nz⟩ := hn
  exact ⟨⟨y,z,fun i => congrArg Subtype.val (hy i),hz,nz⟩⟩

variable {r : Seven k →ₗ[k] PlaneForms k 2}

noncomputable def Frame.combine (f : Frame r) : (Six k × k) →ₗ[k] Seven k :=
  (Fintype.linearCombination k f.y).coprod (LinearMap.toSpanSingleton k (Seven k) f.z)

theorem Frame.combine_bijective (f : Frame r) : Function.Bijective f.combine := by
  letI : Module.Finite k (Seven k) := Module.Finite.of_basis (variableBasis k 6)
  have dim : finrank k (Six k × k) = finrank k (Seven k) := by
    rw [seven_dim,finrank_prod,finrank_self]
    simp [Six]
  have inj : Function.Injective f.combine := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,c⟩ he
    change (∑ i, a i • f.y i) + c • f.z = 0 at he
    have hy := congrArg ((PlaneForms k 2).subtype.comp r) he
    simp only [map_add,map_sum,map_smul,map_zero,LinearMap.comp_apply,Submodule.subtype_apply,
      f.read_y,f.read_z,Submodule.coe_zero,smul_zero,add_zero] at hy
    have ha := sq_independent a hy
    subst a
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,zero_add] at he
    exact Prod.ext rfl ((smul_eq_zero.mp he).resolve_right f.nz)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

theorem Frame.assign (f : Frame r) {W : Type v} [AddCommGroup W] [Module k W]
    (v : Six W) (w : W) :
    ∃ p : Seven k →ₗ[k] W, (∀ i, p (f.y i) = v i) ∧ p f.z = w := by
  let p := (Fintype.linearCombination k v).coprod (LinearMap.toSpanSingleton k W w)
  let e := LinearEquiv.ofBijective f.combine f.combine_bijective
  refine ⟨p.comp e.symm.toLinearMap,?_,?_⟩
  · intro i
    have ey : e (Pi.single i 1,0) = f.y i := by
      change Fintype.linearCombination k f.y (Pi.single i 1) + (0 : k) • f.z = _
      rw [Fintype.linearCombination_apply_single,one_smul,zero_smul,add_zero]
    rw [← ey]
    change p (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    change Fintype.linearCombination k v (Pi.single i 1) + (0 : k) • w = _
    rw [Fintype.linearCombination_apply_single,one_smul,zero_smul,add_zero]
  · have ez : e (0,1) = f.z := by
      change Fintype.linearCombination k f.y 0 + (1 : k) • f.z = _
      rw [map_zero,one_smul,zero_add]
    rw [← ez]
    change p (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    change Fintype.linearCombination k v 0 + (1 : k) • w = _
    rw [map_zero,one_smul,zero_add]

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
