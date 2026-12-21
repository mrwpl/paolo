import FanoThreefolds.NativeGenusTwelveRecognitionResidualOne

/-! If the residual has rank two, the divided quadrics contain all
three multiples of a linear form. Their squares have rank at most nine,
so their quadratic image equation excludes a quartic on the sections. -/

open Module MvPolynomial
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {ρ : R →ₐ[k] k} {V : Submodule k R}

namespace Quadrics
variable {B : Submodule k (PlaneRing k)} {x : PlaneRing k}

private theorem multiplied_rank {U : Submodule k (PlaneRing k)} [FiniteDimensional k U]
    {a : PlaneRing k} (ne : a ≠ 0) :
    finrank k (U.map (LinearMap.mulLeft k a)) = finrank k U := by
  have r := rank_split U (LinearMap.mulLeft k a)
  have mono : Function.Injective (LinearMap.mulLeft k a) :=
    fun _ _ e => mul_left_cancel₀ ne e
  rw [LinearMap.ker_eq_bot.mpr mono,inf_bot_eq,finrank_bot,add_zero] at r
  exact r

private theorem lin_rank (k : Type u) [Field k] : finrank k (Forms k 1) = 3 := by
  rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide

private theorem fourth (rank : finrank k B = 4) (nx : x ≠ 0)
    (all : ∀ t ∈ Forms k 1, x*t ∈ B) :
    ∃ q ∈ B, q ≠ 0 ∧ ∀ a ∈ B, ∃ t ∈ Forms k 1, ∃ c : k, a = x*t+c • q := by
  let A := (Forms k 1).map (LinearMap.mulLeft k x)
  letI : FiniteDimensional k B := Module.finite_of_finrank_pos (by rw [rank]; decide)
  have lo : finrank k A = 3 := (multiplied_rank nx).trans (lin_rank k)
  have sub : A ≤ B := by
    rintro _ ⟨t,ht,rfl⟩
    exact all t ht
  obtain ⟨q,hq,out⟩ := pick_outside B A (by rw [lo,rank]; decide)
  have nq : q ≠ 0 := fun eq => out (eq.symm ▸ A.zero_mem)
  let H := A ⊔ Submodule.span k {q}
  have st : A < H := lt_of_le_of_ne le_sup_left (fun eq => out
    (eq.ge (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton q)))))
  have lt := Submodule.finrank_lt_finrank_of_lt st
  have full : H = B := Submodule.eq_of_le_of_finrank_le
    (sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr hq)) (by omega)
  refine ⟨q,hq,nq,fun a ha => ?_⟩
  obtain ⟨b,hb,d,hd,eq⟩ := Submodule.mem_sup.mp (full.ge ha)
  obtain ⟨t,ht,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hd
  exact ⟨t,ht,c,eq.symm⟩

private theorem mixed_rank (hx : x ∈ Forms k 1) (nx : x ≠ 0) {q : PlaneRing k}
    (hq : q ∈ Forms k 2) (nq : q ≠ 0) :
    finrank k ((Forms k 2).map (LinearMap.mulLeft k x) ⊔
      (Forms k 1).map (LinearMap.mulLeft k q) : Submodule k (PlaneRing k)) ≤ 8 := by
  let U := (Forms k 2).map (LinearMap.mulLeft k x)
  let D := (Forms k 1).map (LinearMap.mulLeft k q)
  have hu : x*q ∈ U := ⟨q,hq,rfl⟩
  have hd : x*q ∈ D := ⟨x,hx,mul_comm q x⟩
  have le : Submodule.span k {x*q} ≤ U ⊓ D :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hu,hd⟩
  have low := Submodule.finrank_mono le
  rw [finrank_span_singleton (mul_ne_zero nx nq)] at low
  have a : finrank k U = 6 := (multiplied_rank nx).trans (forms_rank_two k)
  have b : finrank k D = 3 := (multiplied_rank nq).trans (lin_rank k)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U D
  rw [a,b] at eq
  change finrank k (U ⊔ D : Submodule k (PlaneRing k)) ≤ 8
  omega

theorem small_square (le : B ≤ Forms k 2) (rank : finrank k B = 4)
    (hx : x ∈ Forms k 1) (nx : x ≠ 0) (all : ∀ t ∈ Forms k 1, x*t ∈ B) :
    finrank k (B^2 : Submodule k (PlaneRing k)) ≤ 9 := by
  obtain ⟨q,hq,nq,split⟩ := fourth rank nx all
  let U := (Forms k 2).map (LinearMap.mulLeft k x)
  let D := (Forms k 1).map (LinearMap.mulLeft k q)
  let T := U ⊔ D
  let A := T.map (LinearMap.mulLeft k x)
  let P := Submodule.span k {q*q}
  let H := A ⊔ P
  have size : finrank k H ≤ 9 := by
    have low : finrank k A ≤ 8 := (multiplied_rank nx).le.trans (mixed_rank hx nx (le hq) nq)
    have one : finrank k P = 1 := finrank_span_singleton (mul_ne_zero nq nq)
    have total := Submodule.finrank_sup_add_finrank_inf_eq A P
    change finrank k (A ⊔ P : Submodule k (PlaneRing k)) ≤ 9
    omega
  have mixed (t : PlaneRing k) (ht : t ∈ Forms k 1) : x*t*q ∈ H := by
    have mem : q*t ∈ T := Submodule.mem_sup_right (show q*t ∈ D from ⟨t,ht,rfl⟩)
    exact Submodule.mem_sup_left (show x*t*q ∈ A from
      ⟨q*t,mem,show x*(q*t) = x*t*q by ring⟩)
  refine le_trans (Submodule.finrank_mono ?_) size
  rw [pow_two]
  refine Submodule.mul_le.mpr ?_
  intro a ha b hb
  obtain ⟨s,hs,c,rfl⟩ := split a ha
  obtain ⟨t,ht,d,rfl⟩ := split b hb
  have st : x*s*(x*t) ∈ H := by
    have mem : x*(s*t) ∈ T := Submodule.mem_sup_left
      (show x*(s*t) ∈ U from ⟨_,forms_mul hs ht,rfl⟩)
    exact Submodule.mem_sup_left (show x*s*(x*t) ∈ A from
      ⟨_,mem,show x*(x*(s*t)) = x*s*(x*t) by ring⟩)
  have sq : q*q ∈ H := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  rw [add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_comm q (x*t)]
  exact H.add_mem (H.add_mem st (H.smul_mem d (mixed s hs)))
    (H.add_mem (H.smul_mem c (mixed t ht)) (H.smul_mem c (H.smul_mem d sq)))

end Quadrics

namespace Frame
variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    (f : Frame ρ) (o : Orders V ρ)

include o in
theorem no_quartic {d : Factor (f.leading V 3)} (g : Companion V f d)
    (small : finrank k (d.B^2 : Submodule k (PlaneRing k)) ≤ 9)
    {z : Fin 4 → R} (gen : Submodule.span k (Set.range z) = orderSpace V ρ 3)
    (hz : ∀ i, z i ∈ orderSpace V ρ 3) : NoRelation k z 4 := by
  obtain ⟨w,span,lead⟩ := g.leading_basis gen hz
  have miss : ¬ NoRelation k w 2 := by
    rw [no_relation_iff span]
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]
    exact not_le.mpr (lt_of_le_of_lt small (by decide))
  intro F hF
  by_contra nf
  have ker := f.quartic_kernel o gen d span hz lead (G := F.val) F.property nf hF
  apply miss
  intro G hG
  have mem : G.val ∈ RingHom.ker (aeval (R := k) w) := hG
  rw [ker,Ideal.mem_span_singleton] at mem
  obtain ⟨t,ht⟩ := mem
  by_contra ng
  have nt : t ≠ 0 := right_ne_zero_of_mul (ht ▸ ng : F.val*t ≠ 0)
  have eq := IsHomogeneous.totalDegree G.property ng
  rw [ht,totalDegree_mul_of_isDomain nf nt,IsHomogeneous.totalDegree F.property nf] at eq
  omega

end Frame
end FanoThreefolds.PanelE.GenusTwelveRecognition
