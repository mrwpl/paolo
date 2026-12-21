import FanoThreefolds.NativeGenusSixRecognitionTernaryMinors
import Mathlib.Tactic.LinearCombination

/-! A nonzero dependent triple contracts to zero only on a two-dimensional
pencil with a common linear factor. The pencil determines the relation
up to a scalar. -/

open Module MvPolynomial
open scoped Pointwise

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition.Ternary
variable {k : Type u} [Field k]

theorem prime_line (p : PlaneRing k) (hp : IsHomogeneous p 1) (nonzero : p ≠ 0) :
    Prime p := by
  have degree := hp.totalDegree nonzero
  apply Irreducible.prime
  refine ⟨fun u => ?_, ?_⟩
  · have h := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u).2
    omega
  intro a b eq
  have nz : a * b ≠ 0 := eq ▸ nonzero
  have na := left_ne_zero_of_mul nz
  have nb := right_ne_zero_of_mul nz
  have sum : a.totalDegree + b.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain na nb,← eq,degree]
  have unit {c : PlaneRing k} (ne : c ≠ 0) (d : c.totalDegree = 0) : IsUnit c := by
    have constant := totalDegree_eq_zero_iff_eq_C.mp d
    have h : c.coeff 0 ≠ 0 := fun z => ne (constant.trans (by simp [z]))
    have u : IsUnit (C (c.coeff 0) : PlaneRing k) := (isUnit_iff_ne_zero.mpr h).map C
    exact (congrArg IsUnit constant).mpr u
  by_cases ca : a.totalDegree = 0
  · exact Or.inl (unit na ca)
  exact Or.inr (unit nb (by omega))

theorem scalar_of_dvd {n : ℕ} {x y : PlaneRing k} (hx : x ∈ Forms k n) (hy : y ∈ Forms k n)
    (nx : x ≠ 0) (dvd : x ∣ y) : y ∈ Submodule.span k {x} := by
  by_cases z : y = 0
  · rw [z]; exact Submodule.zero_mem _
  obtain ⟨t,ht⟩ := dvd
  have nt : t ≠ 0 := right_ne_zero_of_mul (ht ▸ z : x*t ≠ 0)
  have rank := IsHomogeneous.totalDegree hy z
  rw [ht,totalDegree_mul_of_isDomain nx nt,IsHomogeneous.totalDegree hx nx] at rank
  apply Submodule.mem_span_singleton.mpr
  refine ⟨t.coeff 0,?_⟩
  rw [MvPolynomial.smul_eq_C_mul,← totalDegree_eq_zero_iff_eq_C.mp
    (show t.totalDegree = 0 by omega),mul_comm,← ht]

theorem divide_quadric {x y : PlaneRing k} (hx : x ∈ Forms k 1) (hy : y ∈ Forms k 2)
    (nx : x ≠ 0) (dvd : x ∣ y) : ∃ t ∈ Forms k 1, y = x*t := by
  by_cases z : y = 0
  · exact ⟨0,Submodule.zero_mem _,by rw [z,mul_zero]⟩
  obtain ⟨t,e⟩ := dvd
  have nt : t ≠ 0 := right_ne_zero_of_mul (e ▸ z : x*t ≠ 0)
  have rank := IsHomogeneous.totalDegree hy z
  rw [e,totalDegree_mul_of_isDomain nx nt,IsHomogeneous.totalDegree hx nx] at rank
  have parts : t = homogeneousComponent 0 t + homogeneousComponent 1 t := by
    simpa only [show t.totalDegree = 1 by omega,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
      using (sum_homogeneousComponent t).symm
  refine ⟨homogeneousComponent 1 t,homogeneousComponent_mem 1 t,?_⟩
  have h := congrArg (homogeneousComponent 2) (e.trans (congrArg (x * ·) parts))
  have a : (x * homogeneousComponent 0 t).IsHomogeneous 1 :=
    IsHomogeneous.mul hx (homogeneousComponent_isHomogeneous 0 t)
  have b : (x * homogeneousComponent 1 t).IsHomogeneous 2 :=
    IsHomogeneous.mul hx (homogeneousComponent_isHomogeneous 1 t)
  have van : homogeneousComponent 2 (x * homogeneousComponent 0 t) = 0 :=
    (homogeneousComponent_of_mem (m := 2) a).trans (if_neg (by decide : (2 : ℕ) ≠ 1))
  simpa only [mul_add,map_add,van,zero_add,homogeneousComponent_eq_self b,
    homogeneousComponent_eq_self hy] using h

structure Pencil (W P : Submodule k (PlaneRing k)) (l : PlaneRing k) : Prop where
  sub : P ≤ W
  dim : finrank k P = 2
  lin : l ∈ Forms k 1
  nz : l ≠ 0
  divides : ∀ f ∈ P, l ∣ f

variable {W : Submodule k (PlaneRing k)} {s t : Ternary k}

private noncomputable def form (k : Type u) [Field k] :
    (Fin 3 → k) →ₗ[k] PlaneRing k where
  toFun a := ∑ i, a i • X i
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]

private theorem form_linear (a : Fin 3 → k) : form k a ∈ Forms k 1 := by
  change (∑ i, a i • (X i : PlaneRing k)) ∈ Forms k 1
  exact Submodule.sum_mem _ (fun i _ => (Forms k 1).smul_mem (a i) (isHomogeneous_X k i))

private theorem form_injective (k : Type u) [Field k] : Function.Injective (form k) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro a ha
  change a = 0
  exact funext (Fintype.linearIndependent_iff.mp (axes_independent k) a ha)

private theorem pair_basis (hs : Relation W s) (nz : s ≠ 0) (dep : ¬ LinearIndependent k s) :
    ∃ f g : PlaneRing k, f ≠ 0 ∧ g ∉ Submodule.span k {f} ∧
      supportSpace s = Submodule.span k {g,f} ∧ finrank k (supportSpace s) = 2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  let f := s i
  have nf : f ≠ 0 := hi
  have other : ∃ j, s j ∉ Submodule.span k {f} := by
    by_contra! h
    choose a ha using fun j => Submodule.mem_span_singleton.mp (h j)
    have prod : form k a * f = 0 := by
      change (∑ j, a j • (X j : PlaneRing k)) * f = 0
      rw [Finset.sum_mul]
      refine Eq.trans ?_ hs.2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc,← mul_smul_comm,ha]
    have zero := (mul_eq_zero.mp prod).resolve_right nf
    have za : a = 0 := form_injective k (zero.trans (map_zero _).symm)
    exact nf ((ha i).symm.trans (by rw [za,Pi.zero_apply,zero_smul]))
  obtain ⟨j,hj⟩ := other
  let g := s j
  let P := Submodule.span k {g,f}
  letI : FiniteDimensional k P :=
    FiniteDimensional.span_of_finite k ((Set.finite_singleton f).insert g)
  letI : FiniteDimensional k (supportSpace s) :=
    FiniteDimensional.span_of_finite k (Set.finite_range s)
  have sub : P ≤ supportSpace s := by
    refine Submodule.span_le.mpr ?_
    rintro z (rfl | hz)
    · exact Submodule.subset_span (Set.mem_range_self j)
    · exact Submodule.subset_span ⟨i,(Set.mem_singleton_iff.mp hz).symm⟩
  have strict : Submodule.span k {f} < P := by
    have hin : f ∈ P := Submodule.subset_span (by simp)
    have hout : g ∈ P := Submodule.subset_span (by simp)
    exact lt_of_le_not_ge ((Submodule.span_singleton_le_iff_mem f P).mpr hin)
      (fun le => hj (le hout))
  have low := Submodule.finrank_lt_finrank_of_lt strict
  rw [finrank_span_singleton nf] at low
  have upper : finrank k (supportSpace s) < 3 := by
    apply lt_of_not_ge
    intro ge
    exact dep (linearIndependent_iff_card_le_finrank_span.mpr
      (show Fintype.card (Fin 3) ≤ finrank k (supportSpace s) by rw [Fintype.card_fin]; exact ge))
  have le := Submodule.finrank_mono sub
  exact ⟨f,g,nf,hj,(Submodule.eq_of_le_of_finrank_le sub (by omega)).symm,by omega⟩

private theorem coefficients (hs : Relation W s) {g f : PlaneRing k}
    (sub : supportSpace s ≤ Submodule.span k {g,f}) :
    ∃ a b : Fin 3 → k, (∀ i, a i • g + b i • f = s i) ∧
      form k a * g + form k b * f = 0 := by
  choose a b hab using fun i =>
    Submodule.mem_span_pair.mp (sub (Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨a,b,hab,?_⟩
  change (∑ i, a i • (X i : PlaneRing k)) * g + (∑ i, b i • (X i : PlaneRing k)) * f = 0
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Eq.trans ?_ hs.2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hab i,mul_add,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]

set_option maxHeartbeats 600000 in
theorem pencil_of_dependent (incl : W ≤ Forms k 2) (hs : Relation W s)
    (nz : s ≠ 0) (dep : ¬ LinearIndependent k s) :
    (∃ l, Pencil W (supportSpace s) l) ∧
      ∀ t : Ternary k, Relation W t → supportSpace t ≤ supportSpace s →
        t ∈ Submodule.span k {s} := by
  obtain ⟨f,g,nf,out,eq,dim⟩ := pair_basis hs nz dep
  have sub : supportSpace s ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hs.1 i)
  have fmem : f ∈ Forms k 2 := incl (sub (eq.ge (Submodule.subset_span (by simp))))
  obtain ⟨u,v,coords,rel⟩ := coefficients hs eq.le
  have na : form k u ≠ 0 := by
    intro e
    have z := rel
    rw [e,zero_mul,zero_add] at z
    have zv := (mul_eq_zero.mp z).resolve_right nf
    have eu : u = 0 := form_injective k (e.trans (map_zero _).symm)
    have ev : v = 0 := form_injective k (zv.trans (map_zero _).symm)
    apply nz
    funext i
    rw [← coords i,eu,ev]
    simp
  have cop : ¬ form k u ∣ form k v := by
    intro dvd
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (scalar_of_dvd (form_linear u) (form_linear v) na dvd)
    have val : form k u * (g + c • f) = 0 := by
      rw [mul_add,mul_smul_comm,← smul_mul_assoc,hc]
      exact rel
    have z := (mul_eq_zero.mp val).resolve_left na
    exact out (Submodule.mem_span_singleton.mpr
      ⟨-c,by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left z).symm⟩)
  have prime := prime_line _ (form_linear u) na
  have dvd : form k u ∣ f := by
    have d : form k u ∣ form k v * f :=
      ⟨-g,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right rel⟩
    exact (prime.dvd_or_dvd d).resolve_left cop
  obtain ⟨l,hl,ef⟩ := divide_quadric (form_linear u) fmem na dvd
  have nl : l ≠ 0 := right_ne_zero_of_mul (ef ▸ nf : form k u * l ≠ 0)
  have eg : g = -(form k v) * l := by
    apply mul_left_cancel₀ na
    have h := rel
    rw [ef] at h
    linear_combination h
  constructor
  · refine ⟨l,sub,dim,hl,nl,?_⟩
    intro p hp
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp (eq.le hp)
    refine ⟨a • (-form k v) + b • form k u,?_⟩
    rw [eg,ef,mul_add,mul_smul_comm,mul_smul_comm,
      mul_comm l (-form k v),mul_comm l (form k u)]
  · intro t ht le
    obtain ⟨a,b,coords',rel'⟩ := coefficients ht (le.trans eq.le)
    have cross : form k u * form k b = form k a * form k v := by
      apply mul_right_cancel₀ nf
      linear_combination (form k u) * rel' - (form k a) * rel
    have da : form k u ∣ form k a :=
      (prime.dvd_or_dvd (show form k u ∣ form k a * form k v from
        ⟨form k b,cross.symm⟩)).resolve_right cop
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (scalar_of_dvd (form_linear u) (form_linear a) na da)
    have cb : c • form k v = form k b := by
      apply mul_left_cancel₀ na
      rw [mul_smul_comm,cross,← hc,smul_mul_assoc]
    have ea : c • u = a := form_injective k ((map_smul (form k) c u).trans hc)
    have eb : c • v = b := form_injective k ((map_smul (form k) c v).trans cb)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,funext fun i => ?_⟩
    rw [Pi.smul_apply,← coords i,← coords' i,← ea,← eb]
    simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]

end FanoThreefolds.PanelE.GenusSixRecognition.Ternary
