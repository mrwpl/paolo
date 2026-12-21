import FanoThreefolds.NativeGenusTwelveRecognitionJetCalculus
import FanoThreefolds.NativeGenusBoundProductSeparation

/-! A linear nonzerodivisor for a relatively prime pair on the plane.
The proof of saturation only uses the two by two minors of a matrix
of coefficients and restriction to the coordinate line. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.CubicPair

variable {k : Type u} [Field k]
open UniqueFactorizationMonoid

def Mobile (W : Submodule k (PlaneRing k)) : Prop :=
  ∀ p : PlaneRing k, Prime p → ∃ w ∈ W, ¬p ∣ w

theorem choose_pair [Infinite k] {W : Submodule k (PlaneRing k)}
    (mobile : Mobile W) (f : PlaneRing k) (hf : f ∈ W) (nf : f ≠ 0) :
    ∃ g ∈ W, g ≠ 0 ∧ IsRelPrime f g := by
  classical
  let T := {p // p ∈ (factors f).toFinset}
  let P (p : T) : Submodule k W :=
    Submodule.comap W.subtype (Submodule.restrictScalars k (Ideal.span {p.val}))
  let H : Option T → Submodule k W := fun x => x.elim ⊥ P
  have proper (i : Option T) : H i ≠ ⊤ := by
    intro ht
    cases i with
    | none =>
      have m : (⟨f,hf⟩ : W) ∈ H none := ht.symm ▸ Submodule.mem_top
      exact nf (congrArg Subtype.val (show (⟨f,hf⟩ : W) = 0 from m))
    | some p =>
      have prime := prime_of_factor p.val (Multiset.mem_toFinset.mp p.property)
      obtain ⟨w,hw,nd⟩ := mobile p.val prime
      have m : (⟨w,hw⟩ : W) ∈ H (some p) := ht.symm ▸ Submodule.mem_top
      exact nd (Ideal.mem_span_singleton.mp m)
  obtain ⟨g,hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H proper
  refine ⟨g.val,g.property,fun e => hg none (show g = 0 from Subtype.ext e),?_⟩
  apply (isRelPrime_iff_no_prime_factors nf).mpr
  intro p pf pg prime
  obtain ⟨r,hr,eq⟩ := exists_mem_factors_of_dvd nf prime.irreducible pf
  apply hg (some (⟨r,Multiset.mem_toFinset.mpr hr⟩ : T))
  exact Ideal.mem_span_singleton.mpr (eq.symm.dvd.trans pg)

private noncomputable def axis : PlaneRing k →ₐ[k] PlaneRing k :=
  aeval fun i => if i = 0 then 0 else X i

private theorem drop (a : PlaneRing k) : X (0 : Fin 3) ∣ a - axis a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [axis]
  | add a b ha hb =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X a i ha =>
    rw [map_mul]
    by_cases h : i = 0
    · subst i
      simp [axis]
    · have e : axis (X i : PlaneRing k) = X i := by simp [axis,h]
      rw [e,← sub_mul]
      exact dvd_mul_of_dvd_left ha _

private theorem split_minor {p q r : PlaneRing k}
    (h : X 2*p = X 1*q-X 0*r) : ∃ a b, p = X 0*a+X 1*b := by
  have e := congrArg (axis (k := k)) h
  simp [axis] at e
  have dv : X (1 : Fin 3) ∣ X 2 * axis p := ⟨axis q,e⟩
  obtain ⟨b,hb⟩ := (X_dvd_mul_iff.mp dv).resolve_left (by simp [X_dvd_X])
  obtain ⟨a,ha⟩ := drop p
  exact ⟨a,b,by rw [← hb,← ha,sub_add_cancel]⟩

variable {f g : PlaneRing k}

private theorem proportional (cp : IsRelPrime f g) (nf : f ≠ 0)
    {x y a b c d t : PlaneRing k} (h : a*f + b*g = x*t) (e : c*f + d*g = y*t) :
    ∃ l, x*d-y*b = l*f ∧ y*a-x*c = l*g := by
  have r : (x*d-y*b)*g = (y*a-x*c)*f := by linear_combination x*e - y*h
  have dv : f ∣ x*d-y*b := cp.dvd_of_dvd_mul_right
    (by rw [r]; exact dvd_mul_left _ _)
  obtain ⟨l,hl⟩ := dv
  refine ⟨l,hl.trans (mul_comm _ _),mul_right_cancel₀ nf ?_⟩
  rw [← r,hl]
  ring

theorem saturated (nf : f ≠ 0) (cp : IsRelPrime f g) (t : PlaneRing k)
    (ann : ∀ i, X i * t ∈ Ideal.span {f,g}) : t ∈ Ideal.span {f,g} := by
  obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp (ann 0)
  obtain ⟨c,d,l⟩ := Ideal.mem_span_pair.mp (ann 1)
  obtain ⟨u,v,h⟩ := Ideal.mem_span_pair.mp (ann 2)
  obtain ⟨p,hp,ep⟩ := proportional cp nf e l
  obtain ⟨q,hq,_⟩ := proportional cp nf e h
  obtain ⟨r,hr,_⟩ := proportional cp nf l h
  have syz : X 2*p = X 1*q-X 0*r := by
    apply mul_right_cancel₀ nf
    rw [sub_mul,mul_assoc,mul_assoc,mul_assoc,← hp,← hq,← hr]
    ring
  obtain ⟨s,w,hw⟩ := split_minor syz
  have dv : X 0 ∣ X 1*(b+w*f) := by
    refine ⟨d-s*f,?_⟩
    rw [hw] at hp
    linear_combination -hp
  have du : X 0 ∣ X 1*(a-w*g) := by
    refine ⟨c+s*g,?_⟩
    rw [hw] at ep
    linear_combination ep
  obtain ⟨a',ha'⟩ := (X_dvd_mul_iff.mp du).resolve_left (by simp [X_dvd_X])
  obtain ⟨b',hb'⟩ := (X_dvd_mul_iff.mp dv).resolve_left (by simp [X_dvd_X])
  refine Ideal.mem_span_pair.mpr ⟨a',b',mul_left_cancel₀ (X_ne_zero (0 : Fin 3)) ?_⟩
  rw [mul_add,← mul_assoc,← mul_assoc,← ha',← hb']
  linear_combination e

theorem regular [Infinite k] (nf : f ≠ 0) (cp : IsRelPrime f g) :
    ∃ L ∈ Forms k 1, ∀ t : PlaneRing k, L*t ∈ Ideal.span {f,g} → t ∈ Ideal.span {f,g} := by
  classical
  let I := Ideal.span {f,g}
  let A := PlaneRing k ⧸ I
  let T := associatedPrimes (PlaneRing k) A
  letI : Finite T := (associatedPrimes.finite (PlaneRing k) A).to_subtype
  let P (p : T) : Submodule k (Forms k 1) :=
    Submodule.comap (Forms k 1).subtype (Submodule.restrictScalars k p.val)
  have no (p : T) : P p ≠ ⊤ := by
    intro top
    obtain ⟨prime,x,eq⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp p.property)
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    have ann (i : Fin 3) : X i * a ∈ I := by
      have mem : X i ∈ p.val := (show (⟨X i,isHomogeneous_X k i⟩ : Forms k 1) ∈ P p
        from top.symm ▸ Submodule.mem_top)
      rw [eq,Submodule.mem_colon_singleton] at mem
      change Ideal.Quotient.mk I (X i) * Ideal.Quotient.mk I a = 0 at mem
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact mem)
    have vanish : Ideal.Quotient.mk I a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (saturated nf cp a ann)
    apply prime.ne_top
    apply top_unique
    intro y _
    rw [eq,Submodule.mem_colon_singleton,vanish,smul_zero]
    exact Submodule.zero_mem _
  obtain ⟨l,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P no
  refine ⟨l.val,l.property,fun t ht => ?_⟩
  by_contra miss
  have bad : l.val ∈ ⋃ p ∈ associatedPrimes (PlaneRing k) A, (p : Set (PlaneRing k)) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    refine ⟨Ideal.Quotient.mk I t,mt Ideal.Quotient.eq_zero_iff_mem.mp miss,?_⟩
    change Ideal.Quotient.mk I l.val * Ideal.Quotient.mk I t = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  obtain ⟨p,hp,m⟩ := Set.mem_iUnion₂.mp bad
  exact avoid ⟨p,hp⟩ m

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem project (n : ℕ) (a q : PlaneRing k) (hq : q ∈ Forms k 3) :
    homogeneousComponent (n+3) (a*q) = homogeneousComponent n a * q := by
  let G := homogeneousSubmodule (Fin 3) k
  have proj (i : ℕ) (f : PlaneRing k) : GradedRing.proj G i f = homogeneousComponent i f := by
    rw [GradedRing.proj_apply, ← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply f i
  rw [← proj,← proj,GradedRing.proj_apply,GradedRing.proj_apply]
  exact DirectSum.coe_decompose_mul_add_of_right_mem G (i := n) (a := a) (show q ∈ G 3 from hq)

theorem representation (hf : f ∈ Forms k 3) (hg : g ∈ Forms k 3) {n : ℕ}
    (p : PlaneRing k) (hp : p ∈ Forms k (n+3)) (mem : p ∈ Ideal.span {f,g}) :
    ∃ a ∈ Forms k n, ∃ b ∈ Forms k n, a*f+b*g=p := by
  obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp mem
  have rel := congrArg (homogeneousComponent (n+3)) eq
  rw [map_add,project n _ _ hf,project n _ _ hg,homogeneousComponent_eq_self hp] at rel
  exact ⟨_,homogeneousComponent_mem n a,_,homogeneousComponent_mem n b,rel⟩

private theorem small_multiple (hf : f ∈ Forms k 3) (nf : f ≠ 0)
    {n : ℕ} (lt : n < 3) {p : PlaneRing k} (hp : p ∈ Forms k n) (dvd : f ∣ p) :
    p = 0 := by
  by_contra ne
  obtain ⟨l,e⟩ := dvd
  have high := IsHomogeneous.totalDegree hp ne
  have nl : l ≠ 0 := right_ne_zero_of_mul (e ▸ ne : f*l ≠ 0)
  rw [e,totalDegree_mul_of_isDomain nf nl,IsHomogeneous.totalDegree hf nf] at high
  omega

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

theorem no_double_annihilator (hf : f ∈ Forms k 3) (hg : g ∈ Forms k 3) (nf : f ≠ 0)
    (cp : IsRelPrime f g) {x y t : PlaneRing k} (hx : x ∈ Forms k 1)
    (hy : y ∈ Forms k 1) (ht : t ∈ Forms k 3)
    (nx : x ≠ 0) (out : y ∉ Submodule.span k {x}) (xt : x*t ∈ Ideal.span {f,g})
    (yt : y*t ∈ Ideal.span {f,g}) : t ∈ Ideal.span {f,g} := by
  obtain ⟨a,ha,b,hb,e⟩ := representation hf hg _ (forms_mul hx ht) xt
  obtain ⟨c,hc,d,hd,r⟩ := representation hf hg _ (forms_mul hy ht) yt
  obtain ⟨l,hl,h'⟩ := proportional cp nf e r
  have zero := small_multiple hf nf (by decide : 2 < 3)
    ((Forms k 2).sub_mem (forms_mul hx hd) (forms_mul hy hb)) ⟨l,hl.trans (mul_comm l f)⟩
  have nl : l = 0 := (mul_eq_zero.mp (hl.symm.trans zero)).resolve_right nf
  rw [nl,zero_mul,sub_eq_zero] at hl h'
  have prime := prime_line x hx nx
  have no : ¬ x ∣ y := fun h => out (scalar_of_dvd hx hy nx h)
  obtain ⟨a',ea⟩ := (prime.dvd_or_dvd (show x ∣ y*a from ⟨_,h'⟩)).resolve_left no
  obtain ⟨b',eb⟩ := (prime.dvd_or_dvd (show x ∣ y*b from ⟨_,hl.symm⟩)).resolve_left no
  refine Ideal.mem_span_pair.mpr ⟨a',b',mul_left_cancel₀ nx ?_⟩
  rw [mul_add,← mul_assoc,← mul_assoc,← ea,← eb,e]

noncomputable abbrev red (f g : PlaneRing k) :=
  (Ideal.Quotient.mkₐ k (Ideal.span {f,g})).toLinearMap

theorem red_zero (p : PlaneRing k) :
    red f g p = 0 ↔ p ∈ Ideal.span {f,g} := Ideal.Quotient.eq_zero_iff_mem

theorem red_mul (x y : PlaneRing k) : red f g (x*y) = red f g x * red f g y :=
  map_mul (Ideal.Quotient.mk (Ideal.span {f,g})) x y

theorem dimension (hf : f ∈ Forms k 3) (hg : g ∈ Forms k 3) (nf : f ≠ 0)
    (cp : IsRelPrime f g) {n : ℕ} (lt : n < 3)
    (E : Submodule k (PlaneRing k)) (deg : E ≤ Forms k (n+3))
    (mul : ∀ a ∈ Forms k n, a*f ∈ E ∧ a*g ∈ E) :
    finrank k (E.map (red f g)) + (finrank k (Forms k n) + finrank k (Forms k n)) =
      finrank k E := by
  letI : FiniteDimensional k E := Submodule.finiteDimensional_of_le deg
  let A := Forms k n
  let H : (A × A) →ₗ[k] PlaneRing k :=
    { toFun := fun q => q.1.val*f+q.2.val*g
      map_add' := by intro x y; simp [add_mul] <;> ring
      map_smul' := by intro c x; simp [smul_mul_assoc,smul_add] }
  have inj : Function.Injective H := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ r
    change x.val*f+y.val*g = 0 at r
    have div : f ∣ y.val*g := ⟨-x.val,by linear_combination r⟩
    have z := small_multiple hf nf lt y.property (cp.dvd_of_dvd_mul_right div)
    rw [z,zero_mul,add_zero] at r
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp r).resolve_right nf)) (Subtype.ext z)
  have ex : LinearMap.range H = E ⊓ LinearMap.ker (red f g) := by
    apply le_antisymm
    · rintro _ ⟨⟨a,b⟩,rfl⟩
      exact ⟨E.add_mem (mul _ a.property).1 (mul _ b.property).2,
        LinearMap.mem_ker.mpr ((red_zero _).mpr (Ideal.mem_span_pair.mpr ⟨a.val,b.val,rfl⟩))⟩
    · intro p hp
      obtain ⟨a,ha,b,hb,e⟩ := representation hf hg p (deg hp.1)
        ((red_zero _).mp (LinearMap.mem_ker.mp hp.2))
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩),e⟩
  have r := LinearMap.finrank_range_of_inj inj
  rw [ex,Module.finrank_prod] at r
  exact (congrArg (fun m => finrank k (E.map (red f g)) + m) r.symm).trans
    (rank_split E (red f g))

end FanoThreefolds.PanelE.GenusTwelveRecognition.CubicPair
