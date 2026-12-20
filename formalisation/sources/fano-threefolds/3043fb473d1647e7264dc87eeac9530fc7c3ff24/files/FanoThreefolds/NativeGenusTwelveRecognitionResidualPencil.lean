import FanoThreefolds.NativeGenusTwelveRecognitionResidualBound

/-! Division of the leading cubic jets by a common line lifts to a
linear map on the triple sections. No subspace of rank three is totally
isotropic for its skew products modulo squares. -/

open Module MvPolynomial
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {ρ : R →ₐ[k] k} {V : Submodule k R} {f : Frame ρ}

structure Companion (V : Submodule k R) (f : Frame ρ) (d : Factor (f.leading V 3)) where
  y : orderSpace V ρ 3 →ₗ[k] R
  mem : ∀ s, y s ∈ orderSpace V ρ 2
  linked : ∀ s, f.lead 3 s.val = d.h * f.lead 2 (y s)

namespace Frame
variable [CharZero k] (f : Frame ρ) (o : Orders V ρ)

include o in
theorem companion (d : Factor (f.leading V 3)) : Nonempty (Companion V f d) := by
  let U := orderSpace V ρ 2
  let Z := orderSpace V ρ 3
  let L := (LinearMap.mulLeft k d.h).comp ((f.lead 2).comp U.subtype)
  have incl (s : Z) : f.lead 3 s.val ∈ LinearMap.range L := by
    obtain ⟨q,hq,e⟩ := d.divide (show f.lead 3 s.val ∈ f.leading V 3 from ⟨_,s.property,rfl⟩)
    obtain ⟨a,ha,ea⟩ := (f.leading_second o).ge (d.quad hq)
    exact ⟨⟨a,ha⟩,show d.h * f.lead 2 a = _ by rw [ea,e]⟩
  let T := ((f.lead 3).comp Z.subtype).codRestrict (LinearMap.range L) incl
  obtain ⟨g,eg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  refine ⟨⟨U.subtype.comp (g.comp T),fun s => (g (T s)).property,fun s => ?_⟩⟩
  exact congrArg Subtype.val (LinearMap.congr_fun eg (T s)).symm

end Frame

namespace Companion
private theorem independent_triple {A B C : Type v}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] (i : A →ₗ[k] B) (j : B →ₗ[k] C)
    (hi : LinearMap.ker i = ⊥) (hj : LinearMap.ker j = ⊥)
    (D : Submodule k B) (mem : ∀ a : A, i a ∈ D) (dim : 3 ≤ finrank k A) :
    ∃ b : Fin 3 → B, (∀ t, b t ∈ D) ∧ LinearIndependent k (j ∘ b) := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R := k) (M := A) (n := 3) dim
  have iv : LinearIndependent k (i ∘ v) := hv.map' i hi
  exact ⟨i ∘ v,fun t => mem (v t),iv.map' j hj⟩

variable [CharZero k] [IsDomain R] [IsAlgClosed k]
    {d : Factor (f.leading V 3)} (g : Companion V f d) (o : Orders V ρ)

noncomputable def cross (s t : orderSpace V ρ 3) : R := g.y s*t.val-g.y t*s.val

theorem sixth (s t : orderSpace V ρ 3) : g.cross s t ∈ orderSpace (V*V) ρ 6 := by
  have first := order_mul (n := 2) (m := 3) (g.mem s) t.property
  have second := order_mul (n := 2) (m := 3) (g.mem t) s.property
  have m := (orderSpace (V*V) ρ (2+3)).sub_mem first second
  refine ⟨m.1,(f.lead_eq_zero_iff m.2).mp ?_⟩
  rw [map_sub,f.lead_mul (n := 2) (m := 3) (g.mem s).2 t.property.2,
    f.lead_mul (n := 2) (m := 3) (g.mem t).2 s.property.2,g.linked,g.linked]
  ring

noncomputable def pairing (s : orderSpace V ρ 3) :
    orderSpace V ρ 3 →ₗ[k] (R ⧸ squareSpace V ρ) :=
  (squareSpace V ρ).mkQ.comp
    ((LinearMap.mulLeft k (g.y s)).comp (orderSpace V ρ 3).subtype -
      (LinearMap.mulRight k s.val).comp g.y)

theorem pairing_mem (s t : orderSpace V ρ 3) :
    g.pairing s t ∈ residualSpace V ρ := ⟨_,g.sixth s t,rfl⟩

theorem pairing_zero (s t : orderSpace V ρ 3) :
    g.pairing s t = 0 ↔ g.cross s t ∈ squareSpace V ρ :=
  Submodule.Quotient.mk_eq_zero (squareSpace V ρ)

private theorem complete_triple (Z : Submodule k R) (rank : finrank k Z = 4)
    (a : Fin 3 → R) (mem : ∀ i, a i ∈ Z) (ia : LinearIndependent k a) :
    ∃ z : Fin 4 → R, (∀ i, z i ∈ Z) ∧ LinearIndependent k z ∧
      Submodule.span k (Set.range z) = Z ∧ z 1 = a 0 ∧ z 2 = a 1 ∧ z 3 = a 2 := by
  let K := Submodule.span k (Set.range a)
  have rk : finrank k K = 3 := (finrank_span_eq_card ia).trans (Fintype.card_fin _)
  letI : FiniteDimensional k K := Module.finite_of_finrank_pos (by rw [rk]; decide)
  obtain ⟨c,hc,nc⟩ := pick_outside Z K (by rw [rk,rank]; decide)
  let z : Fin 4 → R := Fin.cons c a
  have hz (i : Fin 4) : z i ∈ Z := by
    refine Fin.cases ?_ ?_ i
    · exact hc
    · exact fun j => mem j
  have lin : LinearIndependent k z := ia.finCons nc
  refine ⟨z,hz,lin,?_,rfl,rfl,rfl⟩
  letI : FiniteDimensional k Z := Module.finite_of_finrank_pos (by rw [rank]; decide)
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact hz i
  · rw [finrank_span_eq_card lin,Fintype.card_fin,rank] <;> decide

set_option maxHeartbeats 650000 in
include o in
private theorem triple_vanish (b : Fin 3 → orderSpace V ρ 3)
    (ib : LinearIndependent k ((orderSpace V ρ 3).subtype ∘ b))
    (zero : ∀ i j, g.cross (b i) (b j) ∈ squareSpace V ρ) :
    f.lead 2 (g.y (b 0)) = 0 := by
  obtain ⟨z,hz,lin,gen,e₁,e₂,e₃⟩ :=
    complete_triple (orderSpace V ρ 3) (f.dim_third o)
      ((orderSpace V ρ 3).subtype ∘ b) (fun i => (b i).property) ib
  refine f.three_crosses o hz lin gen (a := g.y (b 0)) (b := g.y (b 1))
    (c := g.y (b 2)) (g.mem (b 0)).1 (g.mem (b 1)).1 ?_ ?_ ?_
  · rw [e₃,e₂]
    exact zero 1 2
  · rw [e₁,e₃]
    exact zero 2 0
  · rw [e₂,e₁]
    exact zero 0 1

include o in
theorem no_isotropic (D : Submodule k (orderSpace V ρ 3)) (dim : 3 ≤ finrank k D) :
    ∃ u ∈ D, ∃ v ∈ D, g.pairing u v ≠ 0 := by
  obtain ⟨b,mem,ib⟩ := independent_triple (k := k)
    (A := ↥D) (B := ↥(orderSpace V ρ 3)) (C := R)
    D.subtype (orderSpace V ρ 3).subtype
    (Submodule.ker_subtype D) (Submodule.ker_subtype (orderSpace V ρ 3))
    D (fun a => a.property) dim
  by_contra! iso
  have zero (i j : Fin 3) : g.cross (b i) (b j) ∈ squareSpace V ρ :=
    (g.pairing_zero (b i) (b j)).mp (iso (b i) (mem i) (b j) (mem j))
  have vanish := g.triple_vanish o b ib zero
  have high : f.lead 3 (b 0).val = 0 := by
    rw [g.linked,vanish,mul_zero]
  have ne : (b 0).val ≠ 0 := ib.ne_zero 0
  exact ne (o.no_fourth (b 0).property.1 ((f.lead_eq_zero_iff (b 0).property.2).mp high))

theorem multiply_cross {s u v : orderSpace V ρ 3}
    (hu : g.pairing s u = 0) (hv : g.pairing s v = 0) :
    s.val * g.cross u v ∈ (orderSpace V ρ 3)^3 := by
  have m := Submodule.mul_mem_mul u.property ((g.pairing_zero _ _).mp hv)
  have n := Submodule.mul_mem_mul v.property ((g.pairing_zero _ _).mp hu)
  rw [pow_succ',pow_two]
  rw [show s.val*g.cross u v = u.val*g.cross s v - v.val*g.cross s u by unfold cross; ring]
  exact Submodule.sub_mem _ m n

include g o in
theorem multiply_residual (s : orderSpace V ρ 3)
    (bound : finrank k (residualSpace V ρ) ≤ 1) (T : R)
    (mem : T ∈ orderSpace (V*V) ρ 6) : s.val*T ∈ (orderSpace V ρ 3)^3 := by
  letI := o.finite
  letI := finite_orderSpace V ρ 3
  letI := finite_product (V := V) (U := V)
  letI := finite_orderSpace (V*V) ρ 6
  have size := (g.pairing s).finrank_range_add_finrank_ker
  have sub : LinearMap.range (g.pairing s) ≤ residualSpace V ρ := by
    rintro _ ⟨t,rfl⟩
    exact g.pairing_mem _ _
  have small := (Submodule.finrank_mono sub).trans bound
  rw [f.dim_third o] at size
  obtain ⟨u,hu,v,hv,nz⟩ := g.no_isotropic o (LinearMap.ker (g.pairing s)) (by omega)
  have full : Submodule.span k {g.pairing u v} = residualSpace V ρ :=
    Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (g.pairing_mem _ _))
      (bound.trans (finrank_span_singleton nz).ge)
  let π := (squareSpace V ρ).mkQ
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp
    (full.ge (show π T ∈ residualSpace V ρ from ⟨_,mem,rfl⟩))
  have diff : T - c • g.cross u v ∈ squareSpace V ρ := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change π (T - c • g.cross u v) = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact eq.symm
  have first : s.val*(T-c • g.cross u v) ∈ (orderSpace V ρ 3)^3 := by
    rw [pow_succ',pow_two]
    exact Submodule.mul_mem_mul s.property diff
  have second := g.multiply_cross (s := s) (u := u) (v := v)
    (LinearMap.mem_ker.mp hu) (LinearMap.mem_ker.mp hv)
  rw [mul_sub,mul_smul_comm] at first
  simpa only [sub_add_cancel] using Submodule.add_mem _ first (Submodule.smul_mem _ c second)

end Companion
end FanoThreefolds.PanelE.GenusTwelveRecognition
