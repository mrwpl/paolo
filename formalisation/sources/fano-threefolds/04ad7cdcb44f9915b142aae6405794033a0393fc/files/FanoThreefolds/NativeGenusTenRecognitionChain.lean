import FanoThreefolds.NativeGenusTenRecognitionFirstRows
import FanoThreefolds.NativeGenusBoundCubicRelations

/-! A row pencil with no proportional evaluations in a four-dimensional
space is Hankel. The chain is obtained by rank-nullity, and its entries
are independent by splitting a binary cubic over the original field. -/

open Module Polynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition.Chain
open Sym

variable {k : Type u} [Field k] [IsAlgClosed k]
  {W : Type v} [AddCommGroup W] [Module k W]

private theorem quadratic_root (a b c : k) (nz : c ≠ 0) :
    ∃ t : k, a = -(t * (b + t*c)) := by
  let p : k[X] := C c * Polynomial.X ^ 2 + C b * Polynomial.X + C a
  have ne : p.degree ≠ 0 := by
    intro eq
    have low : p.coeff 2 = 0 := coeff_eq_zero_of_degree_lt (by rw [eq]; norm_num)
    simp [p,coeff_C_mul_X_pow,coeff_C_mul_X,nz] at low
  obtain ⟨t,h⟩ := IsAlgClosed.exists_root p ne
  have r : c*t^2 + b*t + a = 0 := by simpa [Polynomial.IsRoot,p] using h
  exact ⟨t,by linear_combination r⟩

private theorem cubic_root (a b c d : k) (nz : d ≠ 0) :
    ∃ t : k, a = -(t * (b + t*(c+t*d))) := by
  let p : k[X] := C d * Polynomial.X ^ 3 + C c * Polynomial.X ^ 2 + C b * Polynomial.X + C a
  have ne : p.degree ≠ 0 := by
    intro eq
    have low : p.coeff 3 = 0 := coeff_eq_zero_of_degree_lt (by rw [eq]; norm_num)
    simp [p,coeff_C_mul_X_pow,coeff_C_mul_X,nz] at low
  obtain ⟨t,h⟩ := IsAlgClosed.exists_root p ne
  have r : d*t^3 + c*t^2 + b*t + a = 0 := by simpa [Polynomial.IsRoot,p] using h
  exact ⟨t,by linear_combination r⟩

variable (T B : Vec k →ₗ[k] W)
    (reg : ∀ z, z ≠ 0 → LinearIndependent k ![T z,B z])

include reg

private theorem no_hit (z : Vec k) (t : k) (h : B z = t • T z) : z = 0 := by
  by_contra nz
  exact (independent_pair.mp (reg z nz)).2 t h.symm

private theorem first_two {x y : Vec k} (x0 : x ≠ 0) (h : B x = T y) (a b : k)
    (e : a • T x + b • T y = 0) : a = 0 ∧ b = 0 := by
  have r : ∑ i : Fin 2, ![a,b] i • ![T x,B x] i = 0 := by
    rw [Fin.sum_univ_two]
    change a • T x + b • B x = 0
    rwa [h]
  have q := Fintype.linearIndependent_iff.mp (reg x x0) ![a,b] r
  exact ⟨q 0,q 1⟩

private theorem first_three {x y z : Vec k} (x0 : x ≠ 0) (h : B x = T y) (g : B y = T z)
    (a b c : k) (e : a • T x + b • T y + c • T z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have cz : c = 0 := by
    by_contra nz
    obtain ⟨t,et⟩ := quadratic_root a b c nz
    let v := (b + t*c) • x + c • y
    have hit : B v = t • T v := by
      apply sub_eq_zero.mp
      refine Eq.trans ?_ e
      simp only [v,map_add,map_smul,h,g,et]
      module
    have hv := congrArg T (no_hit T B reg v t hit)
    simp only [v,map_add,map_smul,map_zero] at hv
    exact nz (first_two T B reg x0 h _ _ hv).2
  rw [cz,zero_smul,add_zero] at e
  exact ⟨(first_two T B reg x0 h a b e).1,(first_two T B reg x0 h a b e).2,cz⟩

private theorem fourth {x y z : Vec k} (x0 : x ≠ 0) (h : B x = T y) (g : B y = T z)
    (a b c d : k) (e : a • T x + b • T y + c • T z + d • B z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have dz : d = 0 := by
    by_contra nz
    obtain ⟨t,et⟩ := cubic_root a b c d nz
    let v := (b + t*(c+t*d)) • x + (c+t*d) • y + d • z
    have hit : B v = t • T v := by
      apply sub_eq_zero.mp
      refine Eq.trans ?_ e
      simp only [v,map_add,map_smul,h,g,et]
      module
    have hv := congrArg T (no_hit T B reg v t hit)
    simp only [v,map_add,map_smul,map_zero] at hv
    exact nz (first_three T B reg x0 h g _ _ _ hv).2.2
  rw [dz,zero_smul,add_zero] at e
  obtain ⟨a0,b0,c0⟩ := first_three T B reg x0 h g a b c e
  exact ⟨a0,b0,c0,dz⟩

private theorem start [Module.Finite k W] (bound : finrank k W ≤ 4) :
    ∃ x y z : Vec k, x ≠ 0 ∧ B x = T y ∧ B y = T z := by
  let F : (Vec k × Vec k × Vec k) →ₗ[k] (W × W) := {
    toFun w := (B w.1 - T w.2.1,B w.2.1 - T w.2.2)
    map_add' := by intro a b; ext <;> simp [add_sub_add_comm]
    map_smul' := by intro a b; ext <;> simp [smul_sub] }
  have rank := F.finrank_range_add_finrank_ker
  have low := (LinearMap.range F).finrank_le
  have dim : finrank k (Vec k) = 3 := by simp [Vec]
  rw [finrank_prod,finrank_prod,dim] at rank
  rw [finrank_prod] at low
  letI := Module.nontrivial_of_finrank_pos (show 0 < finrank k (LinearMap.ker F) by omega)
  obtain ⟨v,nv⟩ := exists_ne (0 : LinearMap.ker F)
  let x := v.val.1
  let y := v.val.2.1
  let z := v.val.2.2
  have e : (B x - T y,B y - T z) = ((0 : W),0) := v.property
  have h : B x = T y := sub_eq_zero.mp (congrArg Prod.fst e)
  have g : B y = T z := sub_eq_zero.mp (congrArg Prod.snd e)
  refine ⟨x,y,z,?_,h,g⟩
  have inj (a : Vec k) (ha : T a = 0) : a = 0 := by
    by_contra nz
    exact (independent_pair.mp (reg a nz)).1 ha
  intro xz
  have yz := inj y (h.symm.trans (by rw [xz,map_zero]))
  have zz := inj z (g.symm.trans (by rw [yz,map_zero]))
  exact nv (Subtype.ext (Prod.ext xz (Prod.ext yz zz)))

theorem exists_chain [Module.Finite k W] (bound : finrank k W ≤ 4) :
    ∃ x y z : Vec k, B x = T y ∧ B y = T z ∧
      LinearIndependent k ![x,y,z] ∧ LinearIndependent k ![T x,T y,T z,B z] := by
  obtain ⟨x,y,z,nx,h,g⟩ := start T B reg bound
  refine ⟨x,y,z,h,g,Fintype.linearIndependent_iff.mpr ?_,Fintype.linearIndependent_iff.mpr ?_⟩
  · intro a ha i
    have r : a 0 • T x + a 1 • T y + a 2 • T z = 0 := by
      have w := congrArg T ha
      simpa [Fin.sum_univ_succ,add_assoc] using w
    obtain ⟨p,q,s⟩ := first_three T B reg nx h g _ _ _ r
    fin_cases i <;> assumption
  intro a ha i
  have r : a 0 • T x + a 1 • T y + a 2 • T z + a 3 • B z = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using ha
  obtain ⟨p,q,s,t⟩ := fourth T B reg nx h g _ _ _ _ r
  fin_cases i <;> assumption

end FanoThreefolds.PanelE.GenusTenRecognition.Chain
