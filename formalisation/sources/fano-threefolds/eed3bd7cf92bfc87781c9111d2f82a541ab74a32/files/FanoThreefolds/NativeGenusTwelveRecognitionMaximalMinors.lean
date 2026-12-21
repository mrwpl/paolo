import FanoThreefolds.NativeGenusTwelveRecognitionLinearPencil

/-! Recover the four cubics as the signed maximal minors.
The argument uses the order-six division to rule out two relations
on any triple, followed by cancellation with a relatively prime pair. -/

open Module MvPolynomial
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.CubicPair
open Exterior

variable {k : Type u} [Field k] {W : Submodule k (PlaneRing k)}

def NoTriple (W : Submodule k (PlaneRing k)) : Prop :=
  ∀ C P : Fin 3 → PlaneRing k, (∀ i, C i ∈ W) → LinearIndependent k C →
    (∀ i, P i ∈ Forms k 2) → (∀ i j, P i * C j = P j * C i) → P 0 = 0

structure Pencil (W : Submodule k (PlaneRing k)) where
  w : Fin 4 → PlaneRing k
  a : PlaneRing k
  b : PlaneRing k
  mem : ∀ i, w i ∈ W
  ind : LinearIndependent k w
  ha : a ∈ Forms k 1
  hb : b ∈ Forms k 1
  nb : b ≠ 0
  dis : a ∉ Submodule.span k {b}
  eq : a*w 2 + b*w 3 = 0
  forbid : NoTriple W

namespace Pencil
variable (B : Pencil W)

private theorem third {u t r s : PlaneRing k} (hu : u ∈ W)
    (li : LinearIndependent k ![B.w 2,B.w 3,u])
    (ht : t ∈ Forms k 1) (hr : r ∈ Forms k 1) (hs : s ∈ Forms k 1)
    (e : t*u + (r*B.w 2 + s*B.w 3) = 0) : t = 0 := by
  let C₀ := ![B.w 2,B.w 3,u]
  let P := ![B.b*t,-(B.a*t),B.a*s-B.b*r]
  have hc : ∀ i, C₀ i ∈ W := by
    intro i
    fin_cases i
    · exact B.mem 2
    · exact B.mem 3
    · exact hu
  have hp : ∀ i, P i ∈ Forms k 2 := by
    intro i
    fin_cases i
    · exact forms_mul B.hb ht
    · exact (Forms k 2).neg_mem (forms_mul B.ha ht)
    · exact (Forms k 2).sub_mem (forms_mul B.ha hs) (forms_mul B.hb hr)
  have z : P 0 = 0 := by
    apply B.forbid C₀ P hc li hp
    intro i j
    have h₀₁ : B.b*t*B.w 3 = -(B.a*t)*B.w 2 := by linear_combination t*B.eq
    have h₀₂ : B.b*t*u = (B.a*s-B.b*r)*B.w 2 := by linear_combination B.b*e - s*B.eq
    have h₁₂ : -(B.a*t)*u = (B.a*s-B.b*r)*B.w 3 := by linear_combination -B.a*e + r*B.eq
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact h₀₁
      | exact h₀₁.symm
      | exact h₀₂
      | exact h₀₂.symm
      | exact h₁₂
      | exact h₁₂.symm
  exact (mul_eq_zero.mp (show B.b*t = 0 from z)).resolve_left B.nb

noncomputable def row : Fin 4 → PlaneRing k := ![0,0,B.a,B.b]

private theorem supported {p : Fin 4 → PlaneRing k}
    (m : ∀ i, p i ∈ Forms k 1) (h : pairing p B.w = 0)
    (e₀ : p 0 = 0) (e₁ : p 1 = 0) : p ∈ Submodule.span k {B.row} := by
  simp only [pairing_entries,e₀,e₁,zero_mul,zero_add] at h
  have eq : B.b*p 2 = B.a*p 3 := by
    apply mul_right_cancel₀ (B.ind.ne_zero 2)
    linear_combination B.b*h - p 3*B.eq
  have no : ¬ B.b ∣ B.a := fun hd => B.dis (scalar_of_dvd B.hb B.ha B.nb hd)
  have div := ((prime_line _ B.hb B.nb).dvd_or_dvd
    (show B.b ∣ B.a*p 3 from ⟨_,eq.symm⟩)).resolve_left no
  obtain ⟨t,et⟩ := Submodule.mem_span_singleton.mp (scalar_of_dvd B.hb (m 3) B.nb div)
  have e₂ : t • B.a = p 2 := by
    apply mul_left_cancel₀ B.nb
    rw [eq,← et,mul_smul_comm,mul_smul_comm,mul_comm]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨t,?_⟩
  funext i
  fin_cases i <;> simp [row,e₀,e₁,e₂,et]

private theorem out {p : Fin 4 → PlaneRing k}
    (m : ∀ i, p i ∈ Forms k 1) (h : pairing p B.w = 0)
    (out : p ∉ Submodule.span k {B.row}) :
    p 0 ≠ 0 ∧ p 1 ∉ Submodule.span k {p 0} := by
  rw [pairing_entries] at h
  have n : p 0 ≠ 0 := by
    intro e
    have li : LinearIndependent k ![B.w 2,B.w 3,B.w 1] := by
      let g : Fin 3 → Fin 4 := ![2,3,1]
      have inj : Function.Injective g := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [g]
      have eq : ![B.w 2,B.w 3,B.w 1] = B.w ∘ g := by funext i; fin_cases i <;> rfl
      rw [eq]
      exact B.ind.comp g inj
    have p₁ := B.third (B.mem 1) li (m 1) (m 2) (m 3) (by simpa only [e,zero_mul,zero_add] using h)
    exact out (B.supported m ((pairing_entries _ _).trans h) e p₁)
  refine ⟨n,?_⟩
  intro mem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  have li : LinearIndependent k ![B.w 2,B.w 3,B.w 0+c • B.w 1] := by
    apply Fintype.linearIndependent_iff.mpr
    intro d hd
    have z : ∑ i, (![d 2,d 2*c,d 0,d 1] : Fin 4 → k) i • B.w i = 0 := by
      simp [Fin.sum_univ_succ,smul_add,mul_smul] at hd ⊢
      rw [← hd]
      abel
    have v := Fintype.linearIndependent_iff.mp B.ind _ z
    intro j
    fin_cases j
    · exact v 2
    · exact v 3
    · exact v 0
  exact n (B.third (W.add_mem (B.mem 0) (W.smul_mem c (B.mem 1))) li
    (m 0) (m 2) (m 3) (by rw [mul_add,mul_smul_comm,← smul_mul_assoc,hc,add_assoc,h]))

private theorem independent_pair {p q : Fin 4 → PlaneRing k}
    (m : ∀ i, p i ∈ Forms k 1) (h : pairing p B.w = 0)
    (out : p ∉ Submodule.span k {B.row}) (mq : ∀ i, q i ∈ Forms k 1)
    (hq : pairing q B.w = 0) (nq : q ∉ Submodule.span k {p,B.row}) :
    p 0*q 1 - p 1*q 0 ≠ 0 := by
  intro eq
  have e := sub_eq_zero.mp eq
  obtain ⟨np,bad⟩ := B.out m h out
  have no : ¬ p 0 ∣ p 1 := fun hd => bad (scalar_of_dvd (m 0) (m 1) np hd)
  have div := ((prime_line _ (m 0) np).dvd_or_dvd
    (show p 0 ∣ p 1*q 0 from ⟨_,e.symm⟩)).resolve_left no
  obtain ⟨t,et⟩ := Submodule.mem_span_singleton.mp (scalar_of_dvd (m 0) (mq 0) np div)
  have eq₁ : t • p 1 = q 1 := by
    apply mul_left_cancel₀ np
    rw [e,← et,mul_smul_comm,mul_smul_comm,mul_comm]
  have zero : q - t • p ∈ Submodule.span k {B.row} := by
    have mr (i) : (q - t • p) i ∈ Forms k 1 := (Forms k 1).sub_mem (mq i)
      ((Forms k 1).smul_mem _ (m i))
    have hr : pairing (q-t • p) B.w = 0 := by
      simp only [pairing,Pi.sub_apply,Pi.smul_apply,sub_mul,smul_mul_assoc,
        Finset.sum_sub_distrib,← Finset.smul_sum]
      change pairing q B.w - t • pairing p B.w = 0
      rw [hq,h,smul_zero,sub_zero]
    exact B.supported mr hr (sub_eq_zero.mpr et.symm) (sub_eq_zero.mpr eq₁.symm)
  obtain ⟨c,ec⟩ := Submodule.mem_span_singleton.mp zero
  exact nq (Submodule.mem_span_pair.mpr ⟨t,c,by rw [ec]; abel⟩)

theorem rows (bounds : finrank k (Forms k 1 * W : Submodule k (PlaneRing k)) = 9) :
    ∃ p q : Fin 4 → PlaneRing k, (∀ i, p i ∈ Forms k 1) ∧ (∀ i, q i ∈ Forms k 1) ∧
      pairing p B.w = 0 ∧ pairing q B.w = 0 ∧ p 0*q 1-p 1*q 0 ≠ 0 := by
  classical
  obtain ⟨K,fK,rK,hK⟩ := relations B.mem bounds
  letI := fK
  have one : finrank k (Submodule.span k {B.row}) ≤ 1 :=
    (finrank_span_le_card ({B.row} : Set (Fin 4 → PlaneRing k))).trans (by simp)
  obtain ⟨p,hp,np⟩ := pick_outside K (Submodule.span k {B.row}) (by omega)
  let D := Submodule.span k ({p,B.row} : Set (Fin 4 → PlaneRing k))
  letI : Module.Finite k D := Module.Finite.of_fg
    (Submodule.fg_span ((Set.finite_singleton B.row).insert p))
  have two : finrank k D ≤ 2 := by
    refine (finrank_span_le_card ({p,B.row} : Set (Fin 4 → PlaneRing k))).trans ?_
    rw [Set.toFinset_insert,Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨q,hq,nq⟩ := pick_outside K D (by omega)
  obtain ⟨mp,ep⟩ := hK p hp
  obtain ⟨mq,eq⟩ := hK q hq
  exact ⟨p,q,mp,mq,ep,eq,B.independent_pair mp ep np mq eq nq⟩

end Pencil

private theorem prop {S : Type*} [CommRing S] [IsDomain S]
    {a b : S} {w z p q : Fin 4 → S}
    (nb : b ≠ 0) (det : p 0*q 1-p 1*q 0 ≠ 0)
    (w₀ : a*w 2 + b*w 3 = 0) (z₀ : a*z 2 + b*z 3 = 0)
    (wp : pairing p w = 0) (wq : pairing q w = 0)
    (zp : pairing p z = 0) (zq : pairing q z = 0) :
    ∀ i, w 2*z i = z 2*w i := by
  have t : w 2*z 3 = z 2*w 3 := by
    apply mul_left_cancel₀ nb
    linear_combination w 2*z₀ - z 2*w₀
  let d (i : Fin 4) := w 2*z i - z 2*w i
  have row (r) (rw' : pairing r w = 0) (rz : pairing r z = 0) :
      r 0*d 0 + r 1*d 1 = 0 := by
    rw [pairing_entries] at rw' rz
    unfold d
    linear_combination w 2*rz - z 2*rw' - r 3*t
  have u := row p wp zp
  have v := row q wq zq
  intro i
  fin_cases i
  · apply sub_eq_zero.mp
    change d 0 = 0
    apply mul_left_cancel₀ det
    linear_combination q 1*u - p 1*v
  · apply sub_eq_zero.mp
    change d 1 = 0
    apply mul_left_cancel₀ det
    linear_combination -q 0*u + p 0*v
  · exact mul_comm _ _
  · exact t

private theorem scale [Infinite k] (mobile : Mobile W)
    (rank : finrank k W = 4) (le : W ≤ Forms k 3)
    {w z : Fin 4 → PlaneRing k} (mem : ∀ i, w i ∈ W) (ind : LinearIndependent k w)
    (hz : z 2 ∈ Forms k 3) (nz : z 2 ≠ 0)
    (prop : ∀ i, w 2*z i = z 2*w i) :
    ∃ c : k, c ≠ 0 ∧ ∀ i, z i = c • w i := by
  letI : FiniteDimensional k W := Submodule.finiteDimensional_of_le le
  have span : Submodule.span k (Set.range w) = W := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact mem i
    · rw [finrank_span_eq_card ind,Fintype.card_fin,rank]
  have ex : ∀ g ∈ W, z 2*g ∈ Ideal.span {w 2} := by
    intro g hg
    rw [← span] at hg
    induction hg using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      rw [← prop i]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    | zero => rw [mul_zero]; exact (Ideal.span {w 2}).zero_mem
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact (Ideal.span {w 2}).add_mem hx hy
    | smul a x _ hx =>
      rw [mul_smul_comm,Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hx
  obtain ⟨g,hg,_,cp⟩ := choose_pair mobile _ (mem 2) (ind.ne_zero 2)
  have div : w 2 ∣ z 2 := cp.dvd_of_dvd_mul_right (Ideal.mem_span_singleton.mp (ex g hg))
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (scalar_of_dvd (le (mem 2)) hz
    (ind.ne_zero 2) div)
  refine ⟨c,fun e => nz (hc.symm.trans (by rw [e,zero_smul])),fun i => ?_⟩
  apply mul_left_cancel₀ (ind.ne_zero 2)
  rw [prop,← hc,smul_mul_assoc,mul_smul_comm]

theorem maximal_minors [IsAlgClosed k]
    (le : W ≤ Forms k 3) (rank : finrank k W = 4)
    (mobile : Mobile W) (forbid : NoTriple W)
    (bounds : finrank k (Forms k 1 * W : Submodule k (PlaneRing k)) = 9) :
    ∃ L, LinearMinors W L := by
  obtain ⟨w,a,b,mem,ind,ha,hb,nb,dis,eq⟩ := binary_row rank bounds
  let B : Pencil W := ⟨w,a,b,mem,ind,ha,hb,nb,dis,eq,forbid⟩
  obtain ⟨p,q,mp,mq,ep,eq',det⟩ := B.rows bounds
  let L := ![B.row,p,q]
  have first := minor_kernel L 0
  rw [pairing_entries] at first
  change 0*minors L 0 + (0*minors L 1 + (a*minors L 2 + b*minors L 3)) = 0 at first
  rw [zero_mul,zero_mul,zero_add,zero_add] at first
  have relation : ∀ i, w 2*minors L i = minors L 2*w i :=
    prop nb det eq first ep eq' (minor_kernel L 1) (minor_kernel L 2)
  have val : minors L 2 = b*(p 0*q 1-p 1*q 0) := by
    change 0*cof L 0 4 - 0*cof L 0 2 + b*(p 0*q 1-p 1*q 0) = _
    rw [zero_mul,zero_mul,sub_zero,zero_add]
  have nz : minors L 2 ≠ 0 := val.trans_ne (mul_ne_zero nb det)
  have hz : minors L 2 ∈ Forms k 3 := by
    rw [val]
    exact forms_mul hb ((Forms k 2).sub_mem (forms_mul (mp 0) (mq 1)) (forms_mul (mp 1) (mq 0)))
  obtain ⟨c,nc,ec⟩ := scale mobile rank le mem ind hz nz relation
  refine ⟨L,?_,?_,?_⟩
  · intro i j
    fin_cases i
    · change B.row j ∈ Forms k 1
      fin_cases j
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact ha
      · exact hb
    · exact mp j
    · exact mq j
  · intro i
    rw [ec]
    exact W.smul_mem _ (mem i)
  · apply Fintype.linearIndependent_iff.mpr
    intro t ht
    have h : ∑ i, t i • w i = 0 := by
      have zero : c • (∑ i, t i • w i) = 0 := by
        rw [Finset.smul_sum,← ht]
        exact Finset.sum_congr rfl fun i _ => by rw [ec,smul_comm]
      exact (smul_eq_zero.mp zero).resolve_left nc
    exact Fintype.linearIndependent_iff.mp ind t h

end FanoThreefolds.PanelE.GenusTwelveRecognition.CubicPair

namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Frame
open CubicPair
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {R : Type v}
  [CommRing R] [IsDomain R] [Algebra k R] {ρ : R →ₐ[k] k} {V : Submodule k R}

theorem recovered_of_mobile (f : Frame ρ) (o : Orders V ρ)
    (mobile : Mobile (f.leading V 3)) :
    ∃ L, LinearMinors (f.leading V 3) L ∧ ∃ w x a z, Recovered f V L w x a z := by
  have h := mobile_cubic_system f o mobile
  have no : NoTriple (f.leading V 3) := f.no_proportional_triple o h.1.ge
  obtain ⟨L,hL⟩ := maximal_minors (f.leading_le V 3) (f.leading_third_rank o) mobile no h.2.1
  exact ⟨L,hL,f.recover o h.1.ge hL⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition.Frame
