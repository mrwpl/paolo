import FanoThreefolds.NativeGenusNineRecognitionSymmetricFrame

open Module MvPolynomial
open FanoThreefolds.PanelB.LinearSection
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusBound.Products

variable {k : Type u} [Field k] {r : Seven k →ₗ[k] PlaneForms k 2}

abbrev Quad (k : Type u) [Field k] := polyGrading k 6 2

theorem homogeneous_cof {ι : Type*} (Y : Six (MvPolynomial ι k)) {d : ℕ}
    (hY : ∀ i, IsHomogeneous (Y i) d) (i : Fin 6) :
    IsHomogeneous (cof Y i) (d+d) := by
  have h (a b c e : Fin 6) : IsHomogeneous (Y a*Y b-Y c*Y e) (d+d) :=
    ((hY a).mul (hY b)).sub ((hY c).mul (hY e))
  fin_cases i
  · exact h 3 5 4 4
  · exact h 2 4 1 5
  · exact h 1 4 2 3
  · exact h 0 5 2 2
  · exact h 1 2 0 4
  · exact h 0 3 1 1

def Frame.Y (f : Frame r) : Six (MvPolynomial (Fin 7) k) := fun i => (f.y i).val

noncomputable def Frame.block (f : Frame r) : (Six k × Seven k) →ₗ[k] MvPolynomial (Fin 7) k :=
  (Fintype.linearCombination k (cof f.Y)).coprod
    ((LinearMap.mulLeft k f.z.val).comp (Seven k).subtype)

theorem Frame.block_eq (f : Frame r) (a : Six k) (p : Seven k) :
    f.block (a,p) = (∑ i, a i • cof f.Y i) + f.z.val * p.val := rfl

theorem Frame.block_mem (f : Frame r) (x : Six k × Seven k) : f.block x ∈ Quad k := by
  obtain ⟨a,p⟩ := x
  rw [f.block_eq]
  exact (Quad k).add_mem (Submodule.sum_mem _ fun i _ =>
    (Quad k).smul_mem _ (homogeneous_cof f.Y (d:=1) (fun j => (f.y j).property) i))
    ((show IsHomogeneous f.z.val 1 from f.z.property).mul
      (show IsHomogeneous p.val 1 from p.property))

noncomputable def Frame.relation (f : Frame r) : (Six k × Seven k) →ₗ[k] Quad k :=
  f.block.codRestrict (Quad k) f.block_mem

theorem Frame.relation_val (f : Frame r) (a : Six k) (p : Seven k) :
    (f.relation (a,p)).val = (∑ i, a i • cof f.Y i) + f.z.val * p.val := rfl

variable {D : Type v} [CommRing D] [Algebra k D]

theorem cof_eval {ι : Type*} (φ : MvPolynomial ι k →ₐ[k] D)
    (y : Six (MvPolynomial ι k)) (i : Fin 6) :
    φ (cof y i) = cof (fun j => φ (y j)) i :=
  (congrFun (cof_map φ.toRingHom y) i).symm

theorem Frame.evaluate (f : Frame r) (φ : MvPolynomial (Fin 7) k →ₐ[k] D)
    (a : Six k) (p : Seven k) :
    φ (f.relation (a,p)).val = (∑ i, a i • cof (fun j => φ (f.Y j)) i) +
      φ f.z.val * φ p.val := by
  rw [f.relation_val,map_add,map_sum,map_mul]
  simp only [map_smul,cof_eval]

theorem Frame.evaluate_z (f : Frame r) (R : Seven k →ₗ[k] D) (hz : R f.z = 0)
    (a : Six k) (p : Seven k) :
    onForms R (f.relation (a,p)).val = ∑ i, a i • cof (fun j => R (f.y j)) i := by
  rw [f.evaluate,onForms_val,hz,zero_mul,add_zero]
  simp only [Frame.Y,onForms_val]

theorem Frame.injective (f : Frame r) : Function.Injective f.relation := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,p⟩ he
  have ha : a = 0 := by
    apply cof_total
    intro v
    obtain ⟨R,hR,hz⟩ := f.assign v 0
    have h := f.evaluate_z R hz a p
    rw [he,Submodule.coe_zero,map_zero] at h
    simpa only [hR,smul_eq_mul] using h.symm
  subst a
  have hh : (f.relation (0,p)).val = 0 := congrArg Subtype.val he
  rw [f.relation_val] at hh
  simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,zero_add] at hh
  have nz : f.z.val ≠ 0 := fun h => f.nz (Subtype.ext h)
  exact Prod.ext rfl (Subtype.ext ((mul_eq_zero.mp hh).resolve_left nz))

theorem Frame.kernel (f : Frame r) (onto : Function.Surjective r) :
    LinearMap.range f.relation = LinearMap.ker (quadOnPlane r) := by
  letI : Module.Finite k (Seven k) := Module.Finite.of_basis (variableBasis k 6)
  letI : Module.Finite k (Quad k) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 7) k 2)
  have inc : LinearMap.range f.relation ≤ LinearMap.ker (quadOnPlane r) := by
    rintro _ ⟨⟨a,p⟩,rfl⟩
    let R := (PlaneForms k 2).subtype.comp r
    have hz : R f.z = 0 := congrArg Subtype.val f.read_z
    have hy : (fun i => R (f.y i)) = sq MvPolynomial.X := funext f.read_y
    change onForms R (f.relation (a,p)).val = 0
    rw [f.evaluate_z R hz,hy,cof_sq]
    simp
  apply Submodule.eq_of_le_of_finrank_le inc
  rw [LinearMap.finrank_range_of_inj f.injective,finrank_prod,seven_dim]
  exact (quadOnPlane_dim r onto).trans (by simp [Six])

theorem Frame.decompose (f : Frame r) (onto : Function.Surjective r)
    (F : Vec (Quad k)) (van : ∀ i, quadOnPlane r (F i) = 0) :
    ∃ (a : Vec (Six k)) (p : Vec (Seven k)), ∀ i, F i = f.relation (a i,p i) := by
  have hit (i) : F i ∈ LinearMap.range f.relation := by
    rw [f.kernel onto]
    exact LinearMap.mem_ker.mpr (van i)
  choose v hv using fun i => (show ∃ v, f.relation v = F i from hit i)
  exact ⟨fun i => (v i).1,fun i => (v i).2,fun i => (hv i).symm⟩

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
