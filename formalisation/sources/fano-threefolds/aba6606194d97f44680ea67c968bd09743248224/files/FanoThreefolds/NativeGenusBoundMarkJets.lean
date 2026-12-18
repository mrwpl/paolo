import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! Two transverse first-order directions along a smooth marked curve.
The construction uses only the dimensions of the first neighbourhoods
and the surjection of affine coordinate rings. -/

open TrivSqZeroExt

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

noncomputable section

abbrev Inf (k : Type u) := TrivSqZeroExt k k

abbrev residue (k : Type u) [Field k] : Inf k →ₐ[k] k := fstHom k k k

theorem residue_nil (k : Type u) [Field k] : IsNilpotent (RingHom.ker (residue k)) :=
  ⟨2,kerIdeal_sq k k⟩

private theorem pick_equations {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (g : V →ₗ[k] W) (dV : Module.finrank k V = 4) (dW : Module.finrank k W = 2) :
    ∃ (v : Fin 2 → V) (L : V →ₗ[k] (Fin 2 → k)),
      (∀ i, g (v i) = 0) ∧ (∀ i, L (v i) = Pi.single i 1) := by
  letI : Module.Finite k V := Module.finite_of_finrank_pos (show 0 < Module.finrank k V by omega)
  letI : Module.Finite k W := Module.finite_of_finrank_pos (show 0 < Module.finrank k W by omega)
  have r := g.finrank_range_add_finrank_ker
  have le : Module.finrank k (LinearMap.range g) ≤ Module.finrank k W :=
    Submodule.finrank_le _
  obtain ⟨w,h⟩ := exists_linearIndependent_of_le_finrank
    (show 2 ≤ Module.finrank k (LinearMap.ker g) by omega)
  let v : Fin 2 → V := (LinearMap.ker g).subtype ∘ w
  have ind : LinearIndependent k v := h.map' (LinearMap.ker g).subtype (LinearMap.ker g).ker_subtype
  let t := Fintype.linearCombination k v
  obtain ⟨L,inv⟩ := t.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ind.fintypeLinearCombination_injective)
  refine ⟨v,L,fun i => (w i).property,fun i => ?_⟩
  have val : t (Pi.single i 1) = v i := by
    unfold t
    rw [Fintype.linearCombination_apply_single,one_smul]
  exact (congrArg L val).symm.trans (LinearMap.congr_fun inv (Pi.single i 1))

private theorem dual_direction (ρ : A →ₐ[k] k)
    (L : (A ⧸ RingHom.ker ρ ^ 2) →ₗ[k] k) :
    ∃ α : A →ₐ[k] Inf k, (∀ a, (α a).fst = ρ a) ∧
      ∀ a, ρ a = 0 → (α a).snd = L (Ideal.Quotient.mk (RingHom.ker ρ ^ 2) a) := by
  let m := RingHom.ker ρ
  let J := A ⧸ m^2
  let p := Ideal.Quotient.mkₐ k (m^2)
  let D (a : A) := L (p a) - ρ a * L 1
  have prod (a b : A) : D (a*b) = ρ a * D b + D a * ρ b := by
    have mem (t : A) : t - algebraMap k A (ρ t) ∈ m := by
      change ρ (t - algebraMap k A (ρ t)) = 0
      rw [map_sub,ρ.commutes,Algebra.algebraMap_self_apply,sub_self]
    have zero : p ((a - algebraMap k A (ρ a)) * (b - algebraMap k A (ρ b))) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pow_two]
      exact Ideal.mul_mem_mul (mem a) (mem b)
    have eq : p (a*b) = ρ a • p b + ρ b • p a - (ρ a * ρ b) • (1 : J) := by
      rw [map_mul,map_sub,map_sub,p.commutes,p.commutes] at zero
      rw [map_mul,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_one]
      exact sub_eq_zero.mp ((show p a * p b -
          (algebraMap k J (ρ a) * p b + algebraMap k J (ρ b) * p a -
          algebraMap k J (ρ a) * algebraMap k J (ρ b)) =
          (p a - algebraMap k J (ρ a)) * (p b - algebraMap k J (ρ b)) by ring).trans zero)
    unfold D
    rw [eq,map_sub,map_add,map_smul,map_smul,map_smul,map_mul ρ]
    simp only [smul_eq_mul]
    ring
  have const (c : k) : D (algebraMap k A c) = 0 := by
    unfold D
    rw [ρ.commutes,Algebra.algebraMap_self_apply,p.commutes,
      Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,sub_self]
  let α : A →ₐ[k] Inf k :=
    { toFun := fun a => (ρ a,D a)
      map_zero' := by
        apply TrivSqZeroExt.ext
        · exact map_zero ρ
        · change D 0 = 0
          simp [D]
      map_one' := by
        apply TrivSqZeroExt.ext
        · exact map_one ρ
        · change D 1 = 0
          simp [D]
      map_add' := by
        intro a b
        apply TrivSqZeroExt.ext
        · exact map_add ρ a b
        · change D (a+b) = D a + D b
          unfold D
          rw [map_add,map_add,map_add]
          ring
      map_mul' := by
        intro a b
        apply TrivSqZeroExt.ext
        · exact map_mul ρ a b
        · exact prod a b
      commutes' := by
        intro c
        apply TrivSqZeroExt.ext
        · exact ρ.commutes c
        · exact const c }
  refine ⟨α,fun _ => rfl,fun a h => ?_⟩
  change L (p a) - ρ a * L 1 = L (p a)
  rw [h,zero_mul,sub_zero]

/-- The infinitesimal motions evaluate to the two coordinate functionals
on actual equations in the ideal of the curve. -/
theorem transverse_directions (f : A →ₐ[k] B) (sur : Function.Surjective f)
    (ρ : A →ₐ[k] k) (σ : B →ₐ[k] k) (square : ∀ a, σ (f a) = ρ a)
    (dA : Module.finrank k (A ⧸ RingHom.ker ρ ^ 2) = 4)
    (dB : Module.finrank k (B ⧸ RingHom.ker σ ^ 2) = 2) :
    ∃ (a : Fin 2 → A) (α : Fin 2 → A →ₐ[k] Inf k),
      (∀ i, f (a i) = 0) ∧ (∀ i t, (α i t).fst = ρ t) ∧
      ∀ i j, (α i (a j)).snd = if j = i then 1 else 0 := by
  let m := RingHom.ker ρ
  let n := RingHom.ker σ
  have pre : m = n.comap f := by
    ext x
    change ρ x = 0 ↔ σ (f x) = 0
    rw [square]
  have im : (m^2).map f = n^2 := by
    rw [Ideal.map_pow,pre,Ideal.map_comap_of_surjective f sur]
  let g := Ideal.quotientMapₐ (n^2) f (Ideal.map_le_iff_le_comap.mp im.le)
  obtain ⟨v,L,van,dual⟩ := pick_equations g.toLinearMap dA dB
  have lift (i : Fin 2) : ∃ x : A, f x = 0 ∧ Ideal.Quotient.mk (m^2) x = v i := by
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (v i)
    have mem : f t ∈ n^2 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change g (Ideal.Quotient.mk (m^2) t) = 0
      rw [ht]
      exact van i
    rw [← im] at mem
    obtain ⟨w,hw,e⟩ := (Ideal.mem_map_iff_of_surjective f sur).mp mem
    refine ⟨t-w,by rw [map_sub,e,sub_self],?_⟩
    rw [map_sub,Ideal.Quotient.eq_zero_iff_mem.mpr hw,sub_zero,ht]
  choose a ha eq using lift
  choose α hα read using fun i : Fin 2 => dual_direction ρ ((LinearMap.proj i).comp L)
  refine ⟨a,α,ha,hα,fun i j => ?_⟩
  have zero : ρ (a j) = 0 := by rw [← square,ha,map_zero]
  rw [read i _ zero]
  change L (Ideal.Quotient.mk (m^2) (a j)) i = _
  rw [eq,dual]
  simp [Pi.single_apply,eq_comm]

end
end FanoThreefolds.PanelE.GenusBound.Conic
