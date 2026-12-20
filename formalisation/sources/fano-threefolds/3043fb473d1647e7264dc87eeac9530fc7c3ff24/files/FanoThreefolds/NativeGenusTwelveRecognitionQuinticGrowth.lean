import FanoThreefolds.NativeGenusTwelveRecognitionCubicPair
import FanoThreefolds.NativeGenusBoundDerivativePencil

/-! Growth of a mobile four-dimensional system of ternary cubics.
In the quotient by two relatively prime members, equality during the
first multiplication would give a common eigenvector for two ratios. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.CubicPair

variable {k : Type u} [Field k]
section Ratio

variable {A : Type v} [CommRing A] [Algebra k A]

private theorem ratio [IsAlgClosed k]
    (M : Submodule k A) [FiniteDimensional k M] (ne : ∃ t ∈ M, t ≠ 0)
    (h x : A) (inj : Function.Injective fun b => h*b)
    (hit : ∀ b ∈ M, ∃ d ∈ M, x*b = h*d) :
    ∃ (c : k) (t : A), t ∈ M ∧ t ≠ 0 ∧ x*t = c • (h*t) := by
  obtain ⟨b,hb,nb⟩ := ne
  letI : Nontrivial M := ⟨⟨⟨b,hb⟩,0,fun e => nb (congrArg Subtype.val e)⟩⟩
  let F := (LinearMap.mulLeft k h).comp M.subtype
  let G := (LinearMap.mulLeft k x).comp M.subtype
  have mono : Function.Injective F := fun _ _ e => Subtype.ext (inj e)
  obtain ⟨q,hq⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr mono)
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (q.comp G)
  obtain ⟨t,ht⟩ := hc.exists_hasEigenvector
  obtain ⟨d,hd,ed⟩ := hit t.val t.property
  have e : G t = F ⟨d,hd⟩ := ed
  have result : (⟨d,hd⟩ : M) = c • t := by
    calc
      _ = q (F ⟨d,hd⟩) := (LinearMap.congr_fun hq _).symm
      _ = q (G t) := congrArg q e.symm
      _ = c • t := ht.apply_eq_smul
  exact ⟨c,t.val,t.property,fun bad => ht.2 (Subtype.ext bad),
    (e.trans (congrArg F result)).trans (map_smul F c t)⟩

private theorem two_ratios [IsAlgClosed k]
    (M : Submodule k A) [FiniteDimensional k M] (ne : ∃ t ∈ M, t ≠ 0)
    (h x y : A) (inj : Function.Injective fun b => h*b)
    (hitx : ∀ b ∈ M, ∃ d ∈ M, x*b = h*d)
    (hity : ∀ b ∈ M, ∃ d ∈ M, y*b = h*d) :
    ∃ (c d : k) (t : A), t ∈ M ∧ t ≠ 0 ∧ x*t = c • (h*t) ∧ y*t = d • (h*t) := by
  obtain ⟨c,b,hb,nb,ex⟩ := ratio M ne h x inj hitx
  let E : Submodule k A := M ⊓ LinearMap.ker (LinearMap.mulLeft k x - c • LinearMap.mulLeft k h)
  letI : FiniteDimensional k E := Submodule.finiteDimensional_of_le (show E ≤ M from inf_le_left)
  have read (a : A) : a ∈ E ↔ a ∈ M ∧ x*a = c • (h*a) := by
    rw [← sub_eq_zero]
    rfl
  have inv (a : A) (ha : a ∈ E) : ∃ d ∈ E, y*a = h*d := by
    obtain ⟨d,hd,e⟩ := hity a ha.1
    refine ⟨d,(read d).mpr ⟨hd,inj ?_⟩,e⟩
    change h*(x*d) = h*(c • (h*d))
    rw [mul_left_comm h x d,← e,mul_left_comm x y a,((read _).mp ha).2,
      mul_smul_comm,mul_smul_comm,mul_left_comm y h a]
  obtain ⟨d,t,ht,nt,e⟩ := ratio E ⟨b,(read b).mpr ⟨hb,ex⟩,nb⟩ h y inj inv
  exact ⟨c,d,t,ht.1,nt,((read _).mp ht).2,e⟩

private theorem multiply_rank {M N : Submodule k A} [FiniteDimensional k M]
    [FiniteDimensional k N] {h : A} (inj : Function.Injective fun b => h*b)
    (inc : ∀ t ∈ M, h*t ∈ N) :
    finrank k M ≤ finrank k N ∧
      (finrank k N ≤ finrank k M → ∀ u ∈ N, ∃ b ∈ M, u = h*b) := by
  let g := (LinearMap.mulLeft k h).comp M.subtype
  have mono : Function.Injective g := fun _ _ e => Subtype.ext (inj e)
  have sub : LinearMap.range g ≤ N := by
    rintro _ ⟨t,rfl⟩
    exact inc _ t.property
  have rank := LinearMap.finrank_range_of_inj mono
  refine ⟨rank.ge.trans (Submodule.finrank_mono sub),fun small u hu => ?_⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub (small.trans rank.ge)
  obtain ⟨b,hb⟩ := eq.ge hu
  exact ⟨b.val,b.property,hb.symm⟩

end Ratio

private theorem independent_pair (h : PlaneRing k) :
    ∃ x ∈ Forms k 1, ∃ y ∈ Forms k 1, ∀ c d : k,
      x-c • h ≠ 0 ∧ y-d • h ∉ Submodule.span k {x-c • h} := by
  classical
  have rank : finrank k (Forms k 1) = 3 := by
    rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have one : finrank k (Submodule.span k {h}) ≤ 1 :=
    (finrank_span_le_card ({h} : Set (PlaneRing k))).trans (by simp)
  have first : ¬ Forms k 1 ≤ Submodule.span k {h} := by
    intro inc
    have := (Submodule.finrank_mono inc).trans one
    omega
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬ (Forms k 1 : Set (PlaneRing k)) ⊆
    (Submodule.span k {h} : Set (PlaneRing k)) from first)
  let P := Submodule.span k ({h,x} : Set (PlaneRing k))
  letI : Module.Finite k P := Module.Finite.of_fg
    (Submodule.fg_span ((Set.finite_singleton x).insert h))
  have two : finrank k P ≤ 2 := by
    refine (finrank_span_le_card ({h,x} : Set (PlaneRing k))).trans ?_
    rw [Set.toFinset_insert,Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have second : ¬ Forms k 1 ≤ P := by
    intro inc
    have := (Submodule.finrank_mono inc).trans two
    omega
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp (show ¬ (Forms k 1 : Set (PlaneRing k)) ⊆
    (P : Set (PlaneRing k)) from second)
  refine ⟨x,hx,y,hy,fun c d => ⟨fun e => nx (Submodule.mem_span_singleton.mpr
    ⟨c,(sub_eq_zero.mp e).symm⟩),?_⟩⟩
  intro mem
  have a : h ∈ P := Submodule.subset_span (by simp)
  have b : x ∈ P := Submodule.subset_span (by simp)
  have inc : Submodule.span k {x-c • h} ≤ P :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (P.sub_mem b (P.smul_mem _ a))
  have hy' : y ∈ P := by simpa only [sub_add_cancel] using P.add_mem (inc mem) (P.smul_mem d a)
  exact ny hy'

variable {f g : PlaneRing k} {W : Submodule k (PlaneRing k)}

private theorem slope [IsAlgClosed k] (hf : f ∈ Forms k 3) (hg : g ∈ Forms k 3) (nf : f ≠ 0)
    (cp : IsRelPrime f g) (le : W ≤ Forms k 3) (h : PlaneRing k) (hh : h ∈ Forms k 1)
    (inj : Function.Injective (fun y => red f g h*y))
    (dim : finrank k (W.map (red f g)) = 2) :
    3 ≤ finrank k ((Forms k 1 * W : Submodule k (PlaneRing k)).map (red f g)) := by
  letI : FiniteDimensional k W := Submodule.finiteDimensional_of_le le
  letI := finite_product (V := Forms k 1) (U := W)
  let M := W.map (red f g)
  let N := (Forms k 1*W : Submodule k (PlaneRing k)).map (red f g)
  have inc (a : PlaneRing k) (ha : a ∈ Forms k 1) (b) (hb : b ∈ M) : red f g a*b ∈ N := by
    obtain ⟨w,hw,rfl⟩ := hb
    exact ⟨a*w,Submodule.mul_mem_mul ha hw,red_mul _ _⟩
  by_contra fail
  have small : finrank k N ≤ finrank k M := by
    change ¬ 3 ≤ finrank k N at fail
    change finrank k M = 2 at dim
    omega
  have hit (a : PlaneRing k) (ha : a ∈ Forms k 1) (b) (hb : b ∈ M) :
      ∃ d ∈ M, red f g a*b = red f g h*d :=
    (multiply_rank (M := M) (N := N) inj (inc h hh)).2 small _ (inc a ha b hb)
  obtain ⟨x,hx,y,hy,disjoint⟩ := independent_pair h
  have ne : ∃ t ∈ M, t ≠ 0 := by
    by_contra! no
    have bot : M = ⊥ := eq_bot_iff.mpr fun t ht => (show t = 0 from no t ht)
    change finrank k M = 2 at dim
    rw [bot,finrank_bot] at dim
    contradiction
  obtain ⟨c,d,t,ht,nt,tx,ty⟩ := two_ratios M ne _ _ _ inj (hit x hx) (hit y hy)
  obtain ⟨w,hw,rfl⟩ := ht
  have ann (a : PlaneRing k) (r : k) (eq : red f g a*red f g w = r • (red f g h*red f g w)) :
      (a-r • h)*w ∈ Ideal.span {f,g} := by
    rw [← red_zero,red_mul,map_sub,map_smul,sub_mul,smul_mul_assoc,eq,sub_self]
  exact nt ((red_zero _).mpr (no_double_annihilator hf hg nf cp
    ((Forms k 1).sub_mem hx (Submodule.smul_mem _ c hh))
    ((Forms k 1).sub_mem hy (Submodule.smul_mem _ d hh)) (le hw)
    (disjoint c d).1 (disjoint c d).2 (ann x c tx) (ann y d ty)))

private theorem inject_red {h : PlaneRing k}
    (reg : ∀ t, h*t ∈ Ideal.span {f,g} → t ∈ Ideal.span {f,g}) :
    Function.Injective (fun y => red f g h*y) := by
  intro u v e
  apply sub_eq_zero.mp
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (u-v)
  change red f g b = u-v at hb
  rw [← hb,red_zero]
  apply reg
  rw [← red_zero,red_mul,hb,mul_sub]
  exact sub_eq_zero.mpr e

private theorem next_rank (h : PlaneRing k) (hh : h ∈ Forms k 1)
    (inj : Function.Injective (fun y => red f g h*y))
    (le : W ≤ Forms k 3) :
    finrank k ((Forms k 1 * W : Submodule k (PlaneRing k)).map (red f g)) ≤
      finrank k ((Forms k 2 * W : Submodule k (PlaneRing k)).map (red f g)) := by
  letI : FiniteDimensional k W := Submodule.finiteDimensional_of_le le
  letI := finite_product (V := Forms k 1) (U := W)
  letI := finite_product (V := Forms k 2) (U := W)
  refine (multiply_rank (M := (Forms k 1 * W : Submodule k (PlaneRing k)).map (red f g))
    (N := (Forms k 2 * W : Submodule k (PlaneRing k)).map (red f g)) inj ?_).1
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨h*a,?_,red_mul _ _⟩
  have ht := Submodule.mul_mem_mul hh ha
  rw [← mul_assoc,forms_product] at ht
  exact ht

theorem mobile_growth [IsAlgClosed k]
    (le : W ≤ Forms k 3) (rank : finrank k W = 4) (mobile : Mobile W) :
    15 ≤ finrank k (Forms k 2 * W : Submodule k (PlaneRing k)) ∧
      (finrank k (Forms k 2 * W : Submodule k (PlaneRing k)) ≤ 15 →
        finrank k (Forms k 1 * W : Submodule k (PlaneRing k)) = 9) := by
  have nz : W ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at rank
    contradiction
  obtain ⟨f,hf,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨g,hg,_,cp⟩ := choose_pair mobile f hf nf
  obtain ⟨h,hh,reg⟩ := regular nf cp
  have inj := inject_red reg
  have m (a : PlaneRing k) (ha : a ∈ Forms k 0) : a*f ∈ W ∧ a*g ∈ W := by
    have d := Nat.eq_zero_of_le_zero (IsHomogeneous.totalDegree_le ha)
    have e : a = C (a.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp d
    rw [e,← smul_eq_C_mul,← smul_eq_C_mul]
    exact ⟨W.smul_mem _ hf,W.smul_mem _ hg⟩
  have zero := dimension (le hf) (le hg) nf cp (by decide : 0 < 3) W le m
  have d0 : finrank k (Forms k 0) = 1 := by
    rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  rw [rank,d0] at zero
  have size : finrank k (W.map (red f g)) = 2 := by omega
  have bound := slope (le hf) (le hg) nf cp le h hh inj size
  have grow := next_rank h hh inj le
  have mult (n : ℕ) : Forms k n * W ≤ Forms k (n+3) :=
    Submodule.mul_le.mpr (fun _ hx _ hy => forms_mul hx (le hy))
  have p (n : ℕ) (a : PlaneRing k) (ha : a ∈ Forms k n) :
      a*f ∈ Forms k n * W ∧ a*g ∈ Forms k n * W :=
    ⟨Submodule.mul_mem_mul ha hf,Submodule.mul_mem_mul ha hg⟩
  have one := dimension (le hf) (le hg) nf cp (by decide : 1 < 3) _ (mult 1) (p 1)
  have two := dimension (le hf) (le hg) nf cp (by decide : 2 < 3) _ (mult 2) (p 2)
  have d1 : finrank k (Forms k 1) = 3 := by
    rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  rw [d1] at one
  rw [forms_rank_two] at two
  constructor
  · rw [← two]
    exact Nat.add_le_add_right (bound.trans grow) 12
  · intro high
    rw [← two] at high
    rw [← one]
    omega

theorem mobile_cubic_system [IsAlgClosed k] [CharZero k] {R : Type v} [CommRing R]
    [IsDomain R] [Algebra k R] {ρ : R →ₐ[k] k} {V : Submodule k R}
    (f : Frame ρ) (o : Orders V ρ) (mobile : Mobile (f.leading V 3)) :
    finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k)) = 15 ∧
      finrank k (Forms k 1 * f.leading V 3 : Submodule k (PlaneRing k)) = 9 ∧
      orderSpace V ρ 3 * orderSpace V ρ 3 = orderSpace (V*V) ρ 6 := by
  have low := mobile_growth (f.leading_le V 3) (f.leading_third_rank o) mobile
  have high := f.quintic_bound o
  exact ⟨le_antisymm high low.1,low.2 high,f.sixth_products o low.1⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition.CubicPair
