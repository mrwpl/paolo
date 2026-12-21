import FanoThreefolds.NativeGenusTwelveRecognitionOrderedMinors

/-! Division of proportional rows of graph minors. Orthogonality to
the four independent determinant sections ensures that a nonzero row
cannot consist of constant multiples of one section. -/

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open Exterior

abbrev Seven (k : Type u) := Fin 7 → k

namespace Readings
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

noncomputable def project (w : R) (x : Fin 3 → Fin 4 → R) :
    Seven k →ₗ[k] ThreeVector R := Fintype.linearCombination k (columns w x)

theorem project_apply (w : R) (x : Fin 3 → Fin 4 → R) (u : Seven k) (i : Fin 3) :
    project w x u i = u (Fin.castAdd 4 i) • w + ∑ j : Fin 4, u (Fin.natAdd 3 j) • x i j := by
  rw [project,Fintype.linearCombination_apply,Fin.sum_univ_add (a := 3) (b := 4)]
  simp [columns_left,columns_right,Finset.sum_apply,atP,atD,smul_ite]

theorem volume_project (w : R) (x : Fin 3 → Fin 4 → R) (u : Seven k) (p q : ThreeVector R) :
    volume p q (project w x u) = ∑ i, u i • volume p q (columns w x i) := by
  rw [project,Fintype.linearCombination_apply]
  simp only [volume,dot,Finset.sum_apply,Pi.smul_apply,Finset.mul_sum,mul_smul_comm,
    Finset.smul_sum]
  exact Finset.sum_comm

theorem perpendicular (x : Fin 3 → Fin 4 → R) (z : Fin 4 → R)
    (rel : ∀ i, pairing (x i) z = 0) (p : ThreeVector R) :
    ∑ j, dot p (atD x j)*z j = 0 := by
  simp only [dot,atD,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ (rel i)

set_option maxHeartbeats 540000 in
private theorem cramer (x : Fin 3 → Fin 4 → R) (t : Fin 4 → R)
    (h : ∀ i, ∑ j, t j*x i j = 0) (j : Fin 4) :
    t j*minors x 0 = t 0*minors x j := by
  have a := h 0
  have b := h 1
  have c := h 2
  simp [Fin.sum_univ_succ] at a b c
  fin_cases j
  · rfl
  · simp [minors,dual0,dual1,cof,nextRow,lastRow,wedge]
    linear_combination
      (x 1 2*x 2 3-x 1 3*x 2 2)*a +
      (x 2 2*x 0 3-x 2 3*x 0 2)*b +
      (x 0 2*x 1 3-x 0 3*x 1 2)*c
  · simp [minors,dual0,cof,nextRow,lastRow,wedge]
    linear_combination
      (x 1 3*x 2 1-x 1 1*x 2 3)*a +
      (x 2 3*x 0 1-x 2 1*x 0 3)*b +
      (x 0 3*x 1 1-x 0 1*x 1 3)*c
  · simp [minors,dual0,cof,nextRow,lastRow,wedge]
    linear_combination
      (x 1 1*x 2 2-x 1 2*x 2 1)*a +
      (x 2 1*x 0 2-x 2 2*x 0 1)*b +
      (x 0 1*x 1 2-x 0 2*x 1 1)*c

variable [IsDomain R]

theorem kernel_trivial (x : Fin 3 → Fin 4 → R) {z : Fin 4 → R}
    (ind : LinearIndependent k z) (w : R) (nw : w ≠ 0)
    (e : ∀ j, minors x j = w^2*z j) (t : Fin 4 → k)
    (h : ∀ i, ∑ j, t j • x i j = 0) : ∀ j, t j = 0 := by
  have read (j : Fin 4) : t j • z 0 = t 0 • z j := by
    have eq := cramer x (algebraMap k R ∘ t)
      (by intro i; simpa only [Function.comp_apply,Algebra.smul_def] using h i) j
    rw [e,e] at eq
    apply mul_left_cancel₀ (pow_ne_zero 2 nw)
    simpa only [Function.comp_apply,Algebra.smul_def,mul_left_comm (w^2)] using eq
  have zero : t 0 = 0 := by
    by_contra n
    apply pair_independent ind (by decide : (1 : Fin 4) ≠ 0)
    apply (Submodule.smul_mem_iff _ n).mp
    rw [← read]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  intro j
  exact (smul_eq_zero.mp ((read j).trans (by rw [zero,zero_smul]))).resolve_right (ind.ne_zero 0)

private theorem independent_pair {z u : Fin 4 → R} (ind : LinearIndependent k z)
    (rel : ∑ i, u i*z i = 0) (i : Fin 4) (nz : u i ≠ 0) :
    ∃ j, u j ∉ Submodule.span k {u i} := by
  by_contra! h
  choose c hc using fun j => Submodule.mem_span_singleton.mp (h j)
  have zero : ∑ j, c j • z j = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero,Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) rel
    rw [mul_smul_comm,← smul_mul_assoc,hc]
  exact nz ((hc i).symm.trans (by rw [Fintype.linearIndependent_iff.mp ind c zero i,zero_smul]))

theorem scaled_line {V : Submodule k R} (P : Primitive V) {w : R} (nw : w ≠ 0)
    {s t a b : R} (hs : s ∈ scaled V w) (ht : t ∈ scaled V w)
    (ns : s ≠ 0) (nt : t ∉ Submodule.span k {s})
    (ha : a ∈ scaled V w) (hb : b ∈ scaled V w) (eq : s*a = t*b) :
    b ∈ Submodule.span k {s} := by
  obtain ⟨r,hr,h1⟩ := hs
  obtain ⟨u,hu,h2⟩ := ht
  obtain ⟨x,hx,h3⟩ := ha
  obtain ⟨y,hy,h4⟩ := hb
  change w^2*r = s at h1
  change w^2*u = t at h2
  change w^2*x = a at h3
  change w^2*y = b at h4
  subst s t a b
  have nr : r ≠ 0 := right_ne_zero_of_mul ns
  have dep : u ∉ Submodule.span k {r} := by
    intro mem
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp mem
    exact nt (Submodule.mem_span_singleton.mpr ⟨c,(mul_smul_comm _ _ _).symm⟩)
  have e : r*x = u*y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 nw))
    linear_combination eq
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (P.line hr hu nr dep hx hy e)
  exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← hc,mul_smul_comm]⟩

theorem scaled_proportional {V : Submodule k R} (P : Primitive V) {w : R} (nw : w ≠ 0)
    {z u v : Fin 4 → R} (ind : LinearIndependent k z)
    (rel : ∑ i, u i*z i = 0) (nu : u ≠ 0)
    (mu : ∀ i, u i ∈ scaled V w) (mv : ∀ i, v i ∈ scaled V w)
    (eq : ∀ i j, u i*v j = u j*v i) : ∃ c : k, ∀ i, v i = c • u i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
  obtain ⟨j,hj⟩ := independent_pair ind rel i hi
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (scaled_line P nw (mu i) (mu j) hi hj (mv j) (mv i) (eq i j))
  refine ⟨c,fun l => mul_left_cancel₀ (show u i ≠ 0 from hi) ?_⟩
  rw [eq i l,← hc,mul_smul_comm,mul_smul_comm,mul_comm (u l)]

end Readings

namespace Recovered
open Readings
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [Algebra k R] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} {f : Frame ρ}
    {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
    {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R} (h : Recovered f V L w x a z)
include h

theorem project_injective : Function.Injective (project (k := k) w x) := by
  have one : ρ w = 1 := by
    have e := h.ew
    rw [f.lead_zero] at e
    exact MvPolynomial.C_injective (Fin 3) k (e.trans (map_one MvPolynomial.C).symm)
  have zero (i j) : ρ (x i j) = 0 := by
    have mem := (h.tangent i j).2
    rw [pow_one] at mem
    change x i j ∈ RingHom.ker ρ at mem
    exact RingHom.mem_ker.mp mem
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro t ht
  have vanish (i : Fin 3) : t (Fin.castAdd 4 i) = 0 := by
    have eq := congrArg ρ (congrFun ht i)
    simpa only [project_apply,map_add,map_sum,map_smul,zero,one,smul_zero,
      Finset.sum_const_zero,add_zero,smul_eq_mul,mul_one,mul_zero,Pi.zero_apply,map_zero] using eq
  have rest := kernel_trivial x h.independent w h.nonzero h.triple_entries
    (fun j => t (Fin.natAdd 3 j)) (fun i => by
      have eq := congrFun ht i
      simpa only [project_apply,vanish,zero_smul,zero_add,Pi.zero_apply] using eq)
  funext j
  refine Fin.addCases (m := 3) (n := 4) (fun i => ?_) (fun i => ?_) j
  · exact vanish i
  · exact rest i

theorem project_minor (p q : Seven k) (d : Fin 4) :
    volume (project w x p) (project w x q) (atD x d) ∈ scaled V w := by
  rw [rotate,volume_project]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  rw [rotate,volume_project]
  refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
  rw [← columns_right w x d]
  exact h.column_minor _ _ _

theorem dot_injective (p : ThreeVector R) (eq : ∀ j, dot p (atD x j) = 0) : p = 0 := by
  have nz : minors x 0 ≠ 0 := by
    rw [h.triple_entries]
    exact mul_ne_zero (pow_ne_zero _ h.nonzero) (h.independent.ne_zero 0)
  exact funext (Net.independent_rows x nz p eq)

theorem proportional (o : Orders V ρ) (p q t u : Seven k)
    (np : area (project w x p) (project w x q) ≠ 0)
    (eq : ∀ i j, area (project w x p) (project w x q) i * area (project w x t) (project w x u) j =
      area (project w x p) (project w x q) j * area (project w x t) (project w x u) i) :
    ∃ c : k, area (project w x t) (project w x u) = c • area (project w x p) (project w x q) := by
  let A := area (project w x p) (project w x q)
  let B := area (project w x t) (project w x u)
  let a' := fun d => dot A (atD x d)
  let b' := fun d => dot B (atD x d)
  have na : a' ≠ 0 := fun e => np (h.dot_injective A (congrFun e))
  have read (i j) : a' i*b' j = a' j*b' i := by
    simp only [a',b',dot,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro l _
    have rel : A r*B l = A l*B r := eq r l
    linear_combination (atD x i r * atD x j l)*rel
  obtain ⟨c,hc⟩ := scaled_proportional o.primitive h.nonzero h.independent
    (perpendicular x z h.rel A) na (h.project_minor p q) (h.project_minor t u) read
  refine ⟨c,sub_eq_zero.mp (h.dot_injective (B-c • A) ?_)⟩
  intro j
  have v : dot B (atD x j) = c • dot A (atD x j) := hc j
  simpa only [dot,Pi.sub_apply,Pi.smul_apply,sub_mul,smul_mul_assoc,Finset.sum_sub_distrib,
    ← Finset.smul_sum,sub_eq_zero] using v

end Recovered
end FanoThreefolds.PanelE.GenusTwelveRecognition
