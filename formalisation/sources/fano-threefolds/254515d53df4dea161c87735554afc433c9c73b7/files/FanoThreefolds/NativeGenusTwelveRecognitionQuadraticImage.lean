import FanoThreefolds.NativeGenusTwelveRecognitionResidualBound
import FanoThreefolds.NativeGenusBoundChartPrime

/-! Any four-dimensional space of ternary quadrics has a two-dimensional
projective image. We exhibit a prime flag on the homogeneous cone. -/

open Module MvPolynomial
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Quadrics
variable {k : Type u} [Field k]
section
variable {R : Type v} [CommRing R] [Algebra k R]

theorem eval_scale {ι : Type*} (z : ι → R) (c : R) (n : ℕ)
    {F : MvPolynomial ι k} (hF : F ∈ homogeneousSubmodule ι k (n+1)) :
    aeval (fun i => z i * c) F = aeval z F * c^(n+1) := by
  have one {G : MvPolynomial ι k} (hG : G ∈ homogeneousSubmodule ι k 1) :
      aeval (fun i => z i * c) G = aeval z G * c := by
    rw [homogeneousSubmodule_one_eq_span_X] at hG
    refine Submodule.span_induction (p := fun G _ =>
      aeval (fun i => z i * c) G = aeval z G * c) ?_ ?_ ?_ ?_ hG
    · rintro _ ⟨i,rfl⟩
      rw [aeval_X,aeval_X]
    · rw [map_zero,map_zero,zero_mul]
    · intro a b _ _ ea eb
      rw [map_add,map_add,ea,eb,add_mul]
    · intro a b _ e
      rw [map_smul,map_smul,e,smul_mul_assoc]
  induction n generalizing F with
  | zero => rw [one hF,pow_one]
  | succ n ih =>
    have prod : F ∈ homogeneousSubmodule ι k (n+1) * homogeneousSubmodule ι k 1 := by
      rw [← homogeneousSubmodule_one_pow (σ := ι) k (n+1),← pow_succ,
        homogeneousSubmodule_one_pow]
      exact hF
    refine Submodule.mul_induction_on prod ?_ ?_
    · intro a ha b hb
      rw [map_mul (aeval (R := k) (fun i => z i * c)),map_mul (aeval (R := k) z),
        ih ha,one hb,pow_succ c (n+1)]
      ring
    · intro a b ea eb
      rw [map_add,map_add,ea,eb,add_mul]

end

private theorem point [Infinite k] {F : PlaneRing k} {n : ℕ} (h : F ∈ Forms k n)
    (nz : F ≠ 0) : ∃ v : Fin 3 → k, aeval v F ≠ 0 := by
  by_contra! h'
  exact nz (IsHomogeneous.eq_zero_of_forall_eval_eq_zero h (fun x => by
    rw [← aeval_eq_eval]
    exact h' x))

private theorem vanish {A : Type v} [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    (V : Submodule k (PlaneRing k)) [FiniteDimensional k V]
    (F : PlaneRing k →ₗ[k] A) (lt : finrank k A < finrank k V) :
    ∃ x ∈ V, x ≠ 0 ∧ F x = 0 := by
  have bound : finrank k (V.map F) ≤ finrank k A := Submodule.finrank_le _
  have rank := rank_split V F
  have ne : (V ⊓ LinearMap.ker F : Submodule k (PlaneRing k)) ≠ ⊥ := by
    intro eq
    rw [eq,finrank_bot] at rank
    omega
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨x,hx.1,nx,LinearMap.mem_ker.mp hx.2⟩

private theorem witnesses [Infinite k] (B : Submodule k (PlaneRing k))
    (le : B ≤ Forms k 2) (dim : finrank k B = 4) :
    ∃ (l : PlaneRing k) (v : Fin 3 → k), Prime l ∧ l ∈ Forms k 1 ∧ aeval v l = 0 ∧
      (∃ h ∈ B, h ≠ 0 ∧ l ∣ h) ∧ (∃ g ∈ B, ¬ l ∣ g ∧ aeval v g = 0) ∧
      (∃ e ∈ B, aeval v e ≠ 0) := by
  letI : FiniteDimensional k B := Submodule.finiteDimensional_of_le le
  have ne : B ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at dim
    contradiction
  obtain ⟨e,he,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨v,hv⟩ := point (le he) ne
  obtain ⟨g,hg,ng,vg⟩ := vanish B (aeval v).toLinearMap (by rw [finrank_self,dim]; decide)
  obtain ⟨u,ug⟩ := point (le hg) ng
  have r : finrank k (Forms k 1) = 3 := by
    rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  obtain ⟨l,hl,nl,z⟩ := vanish (Forms k 1)
    ((aeval v).toLinearMap.prod (aeval u).toLinearMap)
    (by rw [Module.finrank_prod,finrank_self,r]; decide)
  have vl : aeval v l = 0 := congrArg Prod.fst z
  have ul : aeval u l = 0 := congrArg Prod.snd z
  have div : ¬ l ∣ g := by
    rintro ⟨q,rfl⟩
    exact ug (by rw [map_mul,ul,zero_mul])
  refine ⟨l,v,CubicPair.prime_line _ hl nl,hl,vl,?_,⟨g,hg,div,vg⟩,e,he,hv⟩
  let D := (Forms k 1).map (LinearMap.mulLeft k l)
  have d : finrank k D = 3 := by
    have q := rank_split (Forms k 1) (LinearMap.mulLeft k l)
    have inj : Function.Injective (LinearMap.mulLeft k l) := fun _ _ h => mul_left_cancel₀ nl h
    rw [LinearMap.ker_eq_bot.mpr inj,inf_bot_eq,finrank_bot,add_zero,r] at q
    exact q
  have both : B ⊔ D ≤ Forms k 2 := sup_le le (by
    rintro _ ⟨p,hp,rfl⟩
    exact forms_mul hl hp)
  have max := (Submodule.finrank_mono both).trans (forms_rank_two k).le
  have same := Submodule.finrank_sup_add_finrank_inf_eq B D
  have ok : B ⊓ D ≠ ⊥ := by
    intro eq
    rw [eq,finrank_bot,dim,d] at same
    omega
  obtain ⟨h,hh,nh⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ok
  obtain ⟨t,_,et⟩ := hh.2
  exact ⟨h,hh.1,nh,t,et.symm⟩

noncomputable def ray (v : Fin 3 → k) : PlaneRing k →ₐ[k] PlaneRing k :=
  aeval fun i => C (v i) * MvPolynomial.X 0

private theorem on_ray (v : Fin 3 → k) {p : PlaneRing k} {n : ℕ}
    (hp : p ∈ Forms k (n+1)) :
    ray v p = C (aeval v p) * MvPolynomial.X 0 ^ (n+1) := by
  have val : (aeval (R := k) (fun i => (C (v i) : PlaneRing k))) p =
      C (aeval v p) := by
    let j : k →ₐ[k] PlaneRing k := Algebra.ofId k (PlaneRing k)
    exact (comp_aeval_apply v j p).symm
  unfold ray
  rw [eval_scale (fun i => (C (v i) : PlaneRing k)) _ n hp,val]

private theorem at_origin (v : Fin 3 → k) :
    RingHom.ker (ray v) ≤ RingHom.ker (aeval (R := k) (0 : Fin 3 → k)) := by
  let z := aeval (R := k) (0 : Fin 3 → k)
  have comp : z.comp (ray v) = z := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,z,ray,aeval_X,map_mul,Pi.zero_apply,mul_zero]
  intro p hp
  have eq : ray v p = 0 := hp
  change z p = 0
  exact (DFunLike.congr_fun comp p).symm.trans ((congrArg z eq).trans (map_zero z))

private theorem flag (P Q T S : Ideal (MvPolynomial (Fin 4) k))
    [P.IsPrime] [Q.IsPrime] [T.IsPrime] [S.IsPrime]
    (one : P < Q) (two : Q < T) (three : T < S) :
    P.height ≤ 1 := by
  have hb : (S.height : WithBot ℕ∞) ≤ ↑(4 : ℕ∞) := by
    refine S.height_le_ringKrullDim_of_isPrime.trans ?_
    rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial k (Fin 4),Nat.card_fin]
    norm_num
  have cap : S.height ≤ (4 : ℕ∞) := WithBot.coe_le_coe.mp hb
  have a := Ideal.height_add_one_le_of_lt_of_isPrime one
  have b := Ideal.height_add_one_le_of_lt_of_isPrime two
  have c := Ideal.height_add_one_le_of_lt_of_isPrime three
  exact (ENat.add_le_add_iff_right (by simp : (3 : ℕ∞) ≠ ⊤)).mp (calc
    P.height + 3 = P.height + 1 + 1 + 1 := by rw [add_assoc,add_assoc] <;> rfl
    _ ≤ T.height + 1 := add_le_add ((add_le_add a le_rfl).trans b) le_rfl
    _ ≤ 1 + 3 := c.trans cap)

theorem height_bound [Infinite k] {B : Submodule k (PlaneRing k)}
    (le : B ≤ Forms k 2) (dim : finrank k B = 4)
    {w : Fin 4 → PlaneRing k} (gen : Submodule.span k (Set.range w) = B) :
    (RingHom.ker (aeval (R := k) w)).height ≤ 1 := by
  obtain ⟨l,v,prime,l1,vl,⟨h,hh,nh,lh⟩,⟨g,hg,lg,vg⟩,⟨e,he,ve⟩⟩ := witnesses B le dim
  let F := aeval (R := k) w
  letI : (RingHom.ker F).IsPrime := RingHom.ker_isPrime F
  have lift (x : PlaneRing k) (hx : x ∈ B) : ∃ p, F p = x := by
    have bound : B ≤ LinearMap.range F.toLinearMap := by
      rw [← gen]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact ⟨MvPolynomial.X i,aeval_X _ _⟩
    exact bound hx
  obtain ⟨a,ea⟩ := lift h hh
  obtain ⟨b,eb⟩ := lift g hg
  obtain ⟨c,ec⟩ := lift e he
  let J := Ideal.span {l}
  let T := RingHom.ker (ray v)
  let S := RingHom.ker (aeval (R := k) (0 : Fin 3 → k))
  letI : J.IsPrime := Ideal.isPrime_span_singleton_of_prime prime
  letI : T.IsPrime := RingHom.ker_isPrime _
  letI : S.IsPrime := RingHom.ker_isPrime _
  have sub : J ≤ T := (Ideal.span_singleton_le_iff_mem T).mpr (by
    change ray v l = 0
    rw [on_ray v (n := 0) l1,vl,map_zero,zero_mul])
  have no : ray v e ≠ 0 := by
    rw [on_ray v (n := 1) (le he)]
    exact mul_ne_zero (C_ne_zero.mpr ve) (pow_ne_zero _ (X_ne_zero _))
  have zero : aeval (0 : Fin 3 → k) e = 0 := by
    rw [aeval_zero,Algebra.algebraMap_self_apply,constantCoeff_eq]
    exact (show IsHomogeneous e 2 from le he).coeff_eq_zero (by simp)
  refine flag (RingHom.ker F) (J.comap F) (T.comap F) (S.comap F) ?_ ?_ ?_
  · refine lt_of_le_not_ge (fun p hp => ?_) (fun rev => ?_)
    · change F p ∈ J
      rw [show F p = 0 from hp]
      exact J.zero_mem
    · have ha : a ∈ J.comap F := by
        change F a ∈ Ideal.span {l}
        rw [ea]
        exact Ideal.mem_span_singleton.mpr lh
      exact nh (ea.symm.trans (show F a = 0 from rev ha))
  · refine lt_of_le_not_ge (Ideal.comap_mono sub) (fun rev => ?_)
    have hb : b ∈ T.comap F := by
      change ray v (F b) = 0
      rw [eb,on_ray v (n := 1) (le hg),vg,map_zero,zero_mul]
    have div : l ∣ F b := Ideal.mem_span_singleton.mp (show F b ∈ Ideal.span {l} from rev hb)
    exact lg (eb ▸ div)
  · refine lt_of_le_not_ge (Ideal.comap_mono (at_origin v)) (fun rev => ?_)
    have hc : c ∈ S.comap F := by
      change aeval (0 : Fin 3 → k) (F c) = 0
      rwa [ec]
    exact no ((congrArg (ray v) ec).symm.trans (show ray v (F c) = 0 from rev hc))

end FanoThreefolds.PanelE.GenusTwelveRecognition.Quadrics
