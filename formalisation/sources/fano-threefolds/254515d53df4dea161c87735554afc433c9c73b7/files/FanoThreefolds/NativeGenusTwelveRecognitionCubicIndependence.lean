import FanoThreefolds.NativeGenusTwelveRecognitionJetCalculus
import FanoThreefolds.NativeGenusTwelveRecognitionCubicLine

/-! Division in the complete system excludes cubic relations on the
four triple-point sections. We first write a cubic through a line as
the sum of its two linear equations times quadrics. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
noncomputable section

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

def NoRelation (k : Type u) [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (z : Fin 4 → A) (n : ℕ) : Prop :=
  ∀ F : homogeneousSubmodule (Fin 4) k n, aeval z F.val = 0 → F.val = 0

theorem eval_power {ι : Type*} (k : Type u) [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (z : ι → A) (n : ℕ) :
    (homogeneousSubmodule ι k n).map (aeval z).toLinearMap =
      (Submodule.span k (Set.range z))^n := by
  rw [← homogeneousSubmodule_one_pow,Submodule.map_pow,homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span,← Set.range_comp']
  have e : (fun i => (aeval z : MvPolynomial ι k →ₐ[k] A).toLinearMap (X i)) = z := funext fun i =>
    aeval_X z i
  rw [e]

theorem no_relation_iff {U : Submodule k R} {z : Fin 4 → R}
    (gen : Submodule.span k (Set.range z) = U) (n : ℕ) :
    NoRelation k z n ↔ finrank k (homogeneousSubmodule (Fin 4) k n) ≤
      finrank k (U^n : Submodule k R) := by
  let H := homogeneousSubmodule (Fin 4) k n
  let e : MvPolynomial (Fin 4) k →ₗ[k] R := (aeval z).toLinearMap
  let K := H ⊓ LinearMap.ker e
  letI : FiniteDimensional k K := Submodule.finiteDimensional_of_le
    (show K ≤ H from inf_le_left)
  have r : finrank k (U^n : Submodule k R) + finrank k K = finrank k H := by
    rw [← gen,← eval_power]
    exact rank_split H e
  constructor
  · intro h
    have bot : K = ⊥ := bot_unique fun x hx => show x = 0 from h ⟨x,hx.1⟩ hx.2
    rw [bot,finrank_bot,add_zero] at r
    exact r.ge
  · intro h F vanish
    change finrank k H ≤ _ at h
    have bot : K = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have mem : F.val ∈ K := ⟨F.property,vanish⟩
    exact (show F.val ∈ (⊥ : Submodule k (MvPolynomial (Fin 4) k)) from bot.le mem)


abbrev FourForms (k : Type u) [Field k] (n : ℕ) :=
  homogeneousSubmodule (Fin 4) k n

namespace CubicLine

private theorem linear_diff (r : Fin 4 → MvPolynomial (Fin 4) k)
    (A B : MvPolynomial (Fin 4) k)
    (e : ∀ i, X i - r i = 0 ∨ X i - r i = A ∨ X i - r i = B)
    {F : MvPolynomial (Fin 4) k} (h : F ∈ FourForms k 1) :
    ∃ a b : k, F - aeval r F = a • A + b • B := by
  change F ∈ homogeneousSubmodule (Fin 4) k 1 at h
  rw [homogeneousSubmodule_one_eq_span_X] at h
  refine Submodule.span_induction (p := fun p _ =>
    ∃ a b : k, p - aeval r p = a • A + b • B) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i,rfl⟩
    rw [aeval_X]
    rcases e i with h|h|h
    · exact ⟨0,0,by rw [h,zero_smul,zero_smul,add_zero]⟩
    · exact ⟨1,0,by rw [h,one_smul,zero_smul,add_zero]⟩
    · exact ⟨0,1,by rw [h,zero_smul,one_smul,zero_add]⟩
  · exact ⟨0,0,by simp⟩
  · rintro p q _ _ ⟨a,b,ha⟩ ⟨c,d,hc⟩
    exact ⟨a+c,b+d,by rw [map_add,add_sub_add_comm,ha,hc,add_smul,add_smul,add_add_add_comm]⟩
  · rintro c p _ ⟨a,b,ha⟩
    exact ⟨c*a,c*b,by rw [map_smul,← smul_sub,ha,smul_add,mul_smul,mul_smul]⟩

private theorem homogeneous_diff (r : Fin 4 → MvPolynomial (Fin 4) k)
    (hr : ∀ i, (r i).IsHomogeneous 1)
    (A B : MvPolynomial (Fin 4) k)
    (e : ∀ i, X i - r i = 0 ∨ X i - r i = A ∨ X i - r i = B)
    (n : ℕ) {F : MvPolynomial (Fin 4) k} (h : F ∈ FourForms k (n+1)) :
    ∃ P ∈ FourForms k n, ∃ Q ∈ FourForms k n, F - aeval r F = A*P+B*Q := by
  induction n generalizing F with
  | zero =>
    obtain ⟨a,b,eq⟩ := linear_diff r A B e h
    exact ⟨C a,isHomogeneous_C _ _,C b,isHomogeneous_C _ _,by
      rw [eq,smul_eq_C_mul,smul_eq_C_mul,mul_comm A,mul_comm B]⟩
  | succ n ih =>
    change F ∈ homogeneousSubmodule (Fin 4) k ((n+1)+1) at h
    rw [← homogeneousSubmodule_one_pow,pow_succ,homogeneousSubmodule_one_pow] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro p hp q hq
      obtain ⟨P,hP,Q,hQ,d⟩ := ih hp
      obtain ⟨a,b,w⟩ := linear_diff r A B e hq
      have hy : aeval r p ∈ FourForms k (n+1) := by
        change (aeval r p).IsHomogeneous (n+1)
        simpa only [one_mul] using (show p.IsHomogeneous (n+1) from hp).aeval r hr
      have member (L : MvPolynomial (Fin 4) k) (hL : L ∈ FourForms k n) (c : k) :
          L*q+c • aeval r p ∈ FourForms k (n+1) :=
        Submodule.add_mem _ ((show L.IsHomogeneous n from hL).mul
          (show q.IsHomogeneous 1 from hq)) (Submodule.smul_mem _ _ hy)
      refine ⟨_,member P hP a,_,member Q hQ b,?_⟩
      rw [map_mul]
      calc
        _ = (p-aeval r p)*q + aeval r p*(q-aeval r q) := by ring
        _ = _ := by rw [d,w]; simp only [smul_eq_C_mul]; ring
    · rintro p q ⟨P,hP,Q,hQ,d⟩ ⟨W,hW,T,hT,w⟩
      refine ⟨P+W,Submodule.add_mem _ hP hW,Q+T,Submodule.add_mem _ hQ hT,?_⟩
      rw [map_add,add_sub_add_comm,d,w,mul_add,mul_add,add_add_add_comm]

private theorem remaining : ∀ i j : Fin 4, i ≠ j →
    ∃ a b : Fin 4, a ≠ b ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧
      ∀ l : Fin 4, l = i ∨ l = j ∨ l = a ∨ l = b := by decide

private theorem evaluate_substitution (r : Fin 4 → MvPolynomial (Fin 4) k)
    (v : Fin 4 → k) (F : MvPolynomial (Fin 4) k) :
    eval v (aeval r F) = eval (fun i => eval v (r i)) F := by
  have hc : (eval v).comp (algebraMap k (MvPolynomial (Fin 4) k)) = RingHom.id k :=
    RingHom.ext fun x => eval_C (f := v) x
  rw [map_aeval,hc] <;> rfl

theorem two_products [CharZero k] [IsAlgClosed k]
    (F : MvPolynomial (Fin 4) k) (h : F.IsHomogeneous 3) :
    ∃ A ∈ FourForms k 1, ∃ B ∈ FourForms k 1,
      A ≠ 0 ∧ B ∉ Submodule.span k {A} ∧
      ∃ P ∈ FourForms k 2, ∃ Q ∈ FourForms k 2, F = A*P+B*Q := by
  obtain ⟨i,j,p,q,ne,pi,pj,qi,qj,van⟩ := exists_line F h
  obtain ⟨a,b,ab,ia,ib,ja,jb,all⟩ := remaining i j ne
  let r (l : Fin 4) : MvPolynomial (Fin 4) k := C (p l)*X i + C (q l)*X j
  let A := X a - r a
  let B := X b - r b
  have hr (l : Fin 4) : (r l).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
  have e (l : Fin 4) : X l - r l = 0 ∨ X l - r l = A ∨ X l - r l = B := by
    rcases all l with h|h|h|h
    · left; simp [h,r,pi,qi]
    · left; simp [h,r,pj,qj]
    · exact .inr (.inl (congrArg (fun m => X m - r m) h))
    · exact .inr (.inr (congrArg (fun m => X m - r m) h))
  have sub : aeval r F = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [evaluate_substitution,map_zero]
    have w : (fun i => eval v (r i)) = fun l => v i * p l + v j * q l := by
      funext l
      simp only [r,map_add,map_mul,eval_C,eval_X,mul_comm]
    rw [w]
    exact van _ _
  obtain ⟨P,hP,Q,hQ,eq⟩ := homogeneous_diff r hr A B e 2 h
  rw [sub,sub_zero] at eq
  refine ⟨A,(isHomogeneous_X _ _).sub (hr _),B,(isHomogeneous_X _ _).sub (hr _),?_,?_,
    P,hP,Q,hQ,eq⟩
  · intro zero
    have := congrArg (eval (Pi.single a (1:k))) zero
    simpa [A,r,Pi.single_apply,ia,ja,Ne.symm ia,Ne.symm ja] using this
  · intro mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have := congrArg (eval (Pi.single b (1:k))) hc
    simpa [A,B,r,Pi.single_apply,ib,jb,ab,Ne.symm ib,Ne.symm jb,Ne.symm ab,smul_eq_C_mul] using this

end CubicLine

theorem power_eval {z : Fin 4 → R} {n : ℕ} {P : MvPolynomial (Fin 4) k}
    (h : P ∈ FourForms k n) :
    aeval z P ∈ (Submodule.span k (Set.range z))^n := by
  rw [← eval_power]
  exact ⟨P,h,rfl⟩

namespace Frame

variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} (f : Frame ρ) (o : Orders V ρ)

include f in
theorem cancel_order {x y : R} {m : ℕ} (hx : x ∈ RingHom.ker ρ ^ m)
    (exactx : x ∉ RingHom.ker ρ ^ (m+1)) (n : ℕ)
    (h : x*y ∈ RingHom.ker ρ ^ (m+n)) : y ∈ RingHom.ker ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy := ih (Ideal.pow_le_pow_right (Nat.le_succ (m+n)) h)
    apply (f.lead_eq_zero_iff hy).mp
    have e : f.lead m x * f.lead n y = 0 :=
      (f.lead_mul hx hy).symm.trans (f.lead_high (m+n) h)
    exact (mul_eq_zero.mp e).resolve_left (fun h => exactx ((f.lead_eq_zero_iff hx).mp h))

variable {z : Fin 4 → R} (gen : Submodule.span k (Set.range z) = orderSpace V ρ 3)

include f o gen

theorem triple_linear : NoRelation k z 1 := by
  apply (no_relation_iff gen 1).mpr
  rw [pow_one,f.dim_third o,finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

theorem triple_square : NoRelation k z 2 := by
  apply (no_relation_iff gen 2).mpr
  rw [pow_two,finrank_homogeneousSubmodule,Fintype.card_fin]
  exact f.square_lower o

private theorem triple_evaluation {A : MvPolynomial (Fin 4) k}
    (ha : A ∈ FourForms k 1) :
    aeval z A ∈ orderSpace V ρ 3 := by
  have h := power_eval (z := z) ha
  rwa [gen,pow_one] at h

private theorem square_evaluation {P : MvPolynomial (Fin 4) k}
    (hp : P ∈ FourForms k 2) :
    aeval z P ∈ orderSpace (V*V) ρ 6 := by
  have h := power_eval (z := z) hp
  rw [gen,pow_two] at h
  exact order_product V V ρ 3 3 h

/-- A cubic relation would split along two independent linear equations.
Dividing by a primitive section produces another triple-point section, so
quadratic independence already implies the relation is trivial. -/
theorem triple_cubic : NoRelation k z 3 := by
  rintro ⟨F,hF⟩ vanish
  change aeval z F = 0 at vanish
  change F = 0
  obtain ⟨A,hA,B,hB,ne,out,P,hP,Q,hQ,eq⟩ := CubicLine.two_products F hF
  rw [eq,map_add,map_mul,map_mul] at vanish
  have a := f.triple_evaluation o gen hA
  have b := f.triple_evaluation o gen hB
  have p := f.square_evaluation o gen hP
  have q := f.square_evaluation o gen hQ
  have nz : aeval z A ≠ 0 := fun h => ne (f.triple_linear o gen ⟨_,hA⟩ h)
  have no : aeval z B ∉ Submodule.span k {aeval z A} := by
    intro mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have zero : c • A - B = 0 := by
      refine f.triple_linear o gen ⟨_,(FourForms k 1).sub_mem
        ((FourForms k 1).smul_mem c hA) hB⟩ ?_
      change aeval z (c • A - B) = 0
      rw [map_sub,map_smul,hc,sub_self]
    exact out (Submodule.mem_span_singleton.mpr ⟨c,sub_eq_zero.mp zero⟩)
  have row : aeval z A * aeval z P = aeval z B * (-aeval z Q) := by
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left vanish
  obtain ⟨w,hw,ew⟩ := o.primitive.quad a.1 b.1 nz no p.1 ((V*V : Submodule k R).neg_mem q.1) row
  have ord : w ∈ orderSpace V ρ 3 := by
    refine ⟨hw,f.cancel_order a.2 (fun high => nz (o.no_fourth a.1 high)) 3 ?_⟩
    rw [← ew]
    exact Submodule.neg_mem (RingHom.ker ρ ^ 6 : Ideal R) q.2
  have lift : ∃ W ∈ FourForms k 1, aeval z W = w := by
    change w ∈ (homogeneousSubmodule (Fin 4) k 1).map (aeval z).toLinearMap
    rw [eval_power,gen,pow_one]
    exact ord
  obtain ⟨W,hW,eW⟩ := lift
  have ep : aeval z P = aeval z B * w := by
    apply mul_left_cancel₀ nz
    rw [row,ew,mul_left_comm]
  have zP : P - B*W = 0 := by
    refine f.triple_square o gen ⟨_,(FourForms k 2).sub_mem hP
      ((show B.IsHomogeneous 1 from hB).mul (show W.IsHomogeneous 1 from hW))⟩ ?_
    change aeval z (P-B*W) = 0
    rw [map_sub,map_mul,eW,ep,sub_self]
  have zQ : -Q - A*W = 0 := by
    refine f.triple_square o gen ⟨_,(FourForms k 2).sub_mem ((FourForms k 2).neg_mem hQ)
      ((show A.IsHomogeneous 1 from hA).mul (show W.IsHomogeneous 1 from hW))⟩ ?_
    change aeval z (-Q-A*W) = 0
    rw [map_sub,map_neg,map_mul,eW,ew,sub_self]
  have eQ : Q = -(A*W) := by rw [← sub_eq_zero.mp zQ,neg_neg]
  rw [eq,sub_eq_zero.mp zP,eQ]
  ring

end Frame

namespace Koszul

private noncomputable def omitVar (k : Type u) [Field k] (i : Fin 4) :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k :=
  aeval fun j => if j = i then 0 else X j

private lemma omit_same (i : Fin 4) :
    omitVar k i (X i) = 0 := by
  simp only [omitVar,aeval_X,if_pos rfl,if_true]

private lemma omit_other {i j : Fin 4} (ne : j ≠ i) :
    omitVar k i (X j) = X j := by
  simp only [omitVar,aeval_X,if_neg ne]

private theorem linear_split (i : Fin 4) {f : MvPolynomial (Fin 4) k}
    (hf : f ∈ FourForms k 1) :
    omitVar k i f ∈ FourForms k 1 ∧ ∃ a : k, f = omitVar k i f + a • X i := by
  change f ∈ homogeneousSubmodule (Fin 4) k 1 at hf
  rw [homogeneousSubmodule_one_eq_span_X] at hf
  refine Submodule.span_induction (p := fun f _ =>
    omitVar k i f ∈ FourForms k 1 ∧ ∃ a : k, f = omitVar k i f + a • X i) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j,rfl⟩
    by_cases h : j = i
    · subst j
      rw [omit_same]
      exact ⟨Submodule.zero_mem _,1,by rw [one_smul,zero_add]⟩
    · rw [omit_other h]
      exact ⟨isHomogeneous_X _ _,0,by rw [zero_smul,add_zero]⟩
  · rw [map_zero]
    exact ⟨Submodule.zero_mem _,0,by rw [zero_smul,add_zero]⟩
  · rintro f g _ _ ⟨ff,a,ea⟩ ⟨gg,b,eb⟩
    rw [map_add]
    refine ⟨Submodule.add_mem _ ff gg,a+b,?_⟩
    rw [add_smul,add_add_add_comm,← ea,← eb]
  · rintro a f _ ⟨ff,b,e⟩
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ _ ff,a*b,by rw [mul_smul,← smul_add,← e]⟩

private theorem quadratic_split (i : Fin 4) {f : MvPolynomial (Fin 4) k}
    (hf : f ∈ FourForms k 2) :
    omitVar k i f ∈ FourForms k 2 ∧
      ∃ g ∈ FourForms k 1, f = omitVar k i f + g * X i := by
  have prod : FourForms k 1 * FourForms k 1 = FourForms k 2 := by
    rw [← pow_two]
    exact homogeneousSubmodule_one_pow (σ := Fin 4) k 2
  have h : f ∈ FourForms k 1 * FourForms k 1 := prod.symm.le hf
  refine Submodule.mul_induction_on h ?_ ?_
  · intro f hf g hg
    obtain ⟨ff,a,ea⟩ := linear_split i hf
    obtain ⟨gg,b,eb⟩ := linear_split i hg
    rw [map_mul]
    refine ⟨prod.le (Submodule.mul_mem_mul ff gg),a • g + b • omitVar k i f,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hg) (Submodule.smul_mem _ _ ff),?_⟩
    calc
      _ = (omitVar k i f + a • X i) * g := congrArg (· * g) ea
      _ = omitVar k i f * (omitVar k i g + b • X i) + (a • X i) * g := by
        rw [add_mul,← eb]
      _ = _ := by
        rw [mul_add,add_mul,add_assoc,add_comm (omitVar k i f * (b • X i)),
          mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_comm (X i) g]
  · rintro f g ⟨ff,a,ha,ea⟩ ⟨gg,b,hb,eb⟩
    rw [map_add]
    exact ⟨Submodule.add_mem _ ff gg,a+b,Submodule.add_mem _ ha hb,
      by rw [add_mul,add_add_add_comm,← ea,← eb]⟩

private theorem skew_variables (S : Finset (Fin 4))
    (B : Fin 4 → MvPolynomial (Fin 4) k) (deg : ∀ i, B i ∈ FourForms k 2)
    (rel : ∑ i ∈ S, B i * X i = 0) :
    ∃ C : Fin 4 → Fin 4 → MvPolynomial (Fin 4) k,
      (∀ i j, C i j ∈ FourForms k 1) ∧ (∀ i, C i i = 0) ∧
      (∀ i j, C i j = - C j i) ∧
      (∀ i ∈ S, B i = ∑ j ∈ S, C i j * X j) := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    exact ⟨fun _ _ => 0,fun _ _ => Submodule.zero_mem _,fun _ => rfl,
      fun _ _ => neg_zero.symm,by simp⟩
  | @insert i S hi ih =>
    let E := omitVar k i
    choose G hg eq using fun j => (quadratic_split i (deg j)).2
    have diff (j : Fin 4) : B j = E (B j) + G j * X i := eq j
    rw [Finset.sum_insert hi] at rel
    have erased : ∑ j ∈ S, E (B j) * X j = 0 := by
      have q := congrArg E rel
      rw [map_add,map_mul,show E (X i) = 0 from omit_same i,mul_zero,zero_add,
        map_sum,map_zero] at q
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) q
      have h : j ≠ i := fun e => hi (e ▸ hj)
      rw [map_mul,show E (X j) = X j from omit_other h]
    have row : B i = ∑ j ∈ S, -G j * X j := by
      apply mul_right_cancel₀ (X_ne_zero i)
      rw [Finset.sum_mul,eq_neg_of_add_eq_zero_left rel]
      calc
        _ = (∑ j ∈ S, E (B j) * X j) - ∑ j ∈ S, B j * X j := by rw [erased,zero_sub]
        _ = _ := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have aux (a b c d : MvPolynomial (Fin 4) k) (e : a = b+c*X i) :
              b*d-a*d = -c*d*X i := by rw [e]; ring
          exact aux _ _ _ _ (diff j)
    obtain ⟨C,lin,zero,skew,rows⟩ := ih (fun j => E (B j))
      (fun j => (quadratic_split i (deg j)).1) erased
    let D (j l : Fin 4) := if j = i then (if l = i then 0 else -G l)
      else if l = i then G j else C j l
    refine ⟨D,?_,?_,?_,?_⟩
    · intro j l
      by_cases a : j = i <;> by_cases b : l = i <;>
        simp only [D,a,b,if_pos,if_neg] <;>
        first | exact Submodule.zero_mem _ | exact Submodule.neg_mem _ (hg _)
              | exact hg _ | exact lin _ _
    · intro j
      by_cases a : j = i <;> simp [D,a,zero]
    · intro j l
      by_cases a : j = i <;> by_cases b : l = i <;> simp [D,a,b,skew j l]
    · intro j hj
      rw [Finset.sum_insert hi]
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j
        rw [show D i i = 0 by simp [D],zero_mul,zero_add,row]
        exact Finset.sum_congr rfl fun l hl => by
          have h : l ≠ i := fun e => hi (e ▸ hl)
          simp [D,h]
      · have h : j ≠ i := fun e => hi (e ▸ hj)
        rw [diff j,show E (B j) = _ from rows j hj,add_comm,show D j i = G j by simp [D,h]]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by
          have a : l ≠ i := fun e => hi (e ▸ hl)
          simp [D,h,a]

end Koszul

theorem skew_correction {U : Submodule k R} {z : Fin 4 → R}
    (gen : Submodule.span k (Set.range z) = U) (free : NoRelation k z 3)
    (S : Finset (Fin 4)) (B : Fin 4 → R) (mem : ∀ i, B i ∈ U*U)
    (rel : ∑ i ∈ S, B i * z i = 0) :
    ∃ C : Fin 4 → Fin 4 → R, (∀ i j, C i j ∈ U) ∧ (∀ i, C i i = 0) ∧
      (∀ i j, C i j = - C j i) ∧ ∀ i ∈ S, B i = ∑ j ∈ S, C i j * z j := by
  have lift (i : Fin 4) : ∃ F ∈ FourForms k 2, aeval z F = B i := by
    change B i ∈ (homogeneousSubmodule (Fin 4) k 2).map (aeval z).toLinearMap
    rw [eval_power,gen,pow_two]
    exact mem i
  choose F hf eq using lift
  have vanish : (∑ i ∈ S, F i * X i) = 0 := by
    have h : (∑ i ∈ S, F i * X i) ∈ FourForms k 3 :=
      Submodule.sum_mem _ fun i _ =>
        (show (F i).IsHomogeneous 2 from hf i).mul (isHomogeneous_X k i)
    refine free ⟨_,h⟩ ?_
    change aeval z (∑ i ∈ S, F i * X i) = 0
    simpa only [map_sum,map_mul,aeval_X,eq] using
      (show (∑ i ∈ S, B i * z i) = 0 from rel)
  obtain ⟨C,lin,diag,skew,rows⟩ := Koszul.skew_variables S F hf vanish
  refine ⟨fun i j => aeval z (C i j),?_,?_,?_,?_⟩
  · intro i j
    have h : aeval z (C i j) ∈
        (homogeneousSubmodule (Fin 4) k 1).map (aeval z).toLinearMap := ⟨_,lin i j,rfl⟩
    rwa [eval_power,gen,pow_one] at h
  · intro i
    change aeval z (C i i) = 0
    rw [diag i,map_zero]
  · intro i j
    change aeval z (C i j) = -aeval z (C j i)
    rw [skew i j,map_neg]
  · intro i hi
    rw [← eq i,rows i hi,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,aeval_X]

theorem pair_independent {z : Fin 4 → R} (ind : LinearIndependent k z)
    {i j : Fin 4} (ne : i ≠ j) : z i ∉ Submodule.span k {z j} := by
  simpa only [Set.image_singleton] using
    ind.notMem_span_image (show i ∉ ({j} : Set (Fin 4)) from ne)

end
end FanoThreefolds.PanelE.GenusTwelveRecognition
