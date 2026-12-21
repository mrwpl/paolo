import FanoThreefolds.NativeGenusSevenRecognitionCubicProducts
import FanoThreefolds.NativeGenusSevenRecognitionSymmetricPencil

section PolarAlternatives

/-! For ternary quadrics the polar pairing either has an orthogonal
pair of nonzero vectors or a nonsingular annihilator with a normalized basis. -/

open MvPolynomial Module
universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

abbrev Directions (k : Type u) := Fin 3 → k
variable {k : Type u} [Field k]

theorem linear_add (x y : Directions k) {a : PlaneRing k} (ha : a ∈ Forms k 1) :
    aeval (x+y) a = aeval x a + aeval y a := by
  unfold Forms at ha
  rw [homogeneousSubmodule_one_eq_span_X] at ha
  refine Submodule.span_induction (p := fun z _ =>
    aeval (x+y) z = aeval x z + aeval y z) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i,rfl⟩
    simp only [aeval_X,Pi.add_apply]
  · simp
  · intro a b _ _ h g
    rw [map_add,map_add,map_add,h,g,add_add_add_comm]
  · intro c a _ h
    rw [map_smul,map_smul,map_smul,h,smul_add]

theorem linear_smul (x : Directions k) (c : k) {a : PlaneRing k} (ha : a ∈ Forms k 1) :
    aeval (c • x) a = c * aeval x a := by
  unfold Forms at ha
  rw [homogeneousSubmodule_one_eq_span_X] at ha
  refine Submodule.span_induction (p := fun z _ =>
    aeval (c • x) z = c * aeval x z) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i,rfl⟩
    simp only [aeval_X,Pi.smul_apply,smul_eq_mul]
  · simp
  · intro a b _ _ h g
    rw [map_add,map_add,h,g,mul_add]
  · intro d a _ h
    rw [map_smul,map_smul,h,mul_smul_comm]

noncomputable def mixedEval (p q : Directions k) : Dual k (PlaneRing k) :=
  (aeval (R := k) (p+q)).toLinearMap - (aeval (R := k) p).toLinearMap -
    (aeval (R := k) q).toLinearMap

theorem mixed_eval (p q : Directions k) (F : PlaneRing k) :
    mixedEval p q F = aeval (p+q) F - aeval p F - aeval q F := rfl

theorem mixed_mul (p q : Directions k) {a b : PlaneRing k}
    (ha : a ∈ Forms k 1) (hb : b ∈ Forms k 1) :
    mixedEval p q (a*b) = aeval p a * aeval q b + aeval q a * aeval p b := by
  rw [mixed_eval,map_mul,map_mul,map_mul,linear_add _ _ ha,linear_add _ _ hb]
  ring

theorem quadric_ext {g h : Dual k (PlaneRing k)}
    (eq : ∀ a ∈ Forms k 1, ∀ b ∈ Forms k 1, g (a*b) = h (a*b))
    {F : PlaneRing k} (hF : F ∈ Forms k 2) : g F = h F := by
  have t : F ∈ Forms k 1 * Forms k 1 := (forms_product 1 1).ge hF
  refine Submodule.mul_induction_on t eq ?_
  intro a b ha hb
  rw [map_add,map_add,ha,hb]

theorem mixed_sym (p q : Directions k) : mixedEval p q = mixedEval q p := by
  apply LinearMap.ext
  intro F
  rw [mixed_eval,mixed_eval,add_comm p q,sub_right_comm]

theorem mixed_add (p q r : Directions k) {F : PlaneRing k} (hF : F ∈ Forms k 2) :
    mixedEval (p+q) r F = mixedEval p r F + mixedEval q r F := by
  change mixedEval (p+q) r F = (mixedEval p r + mixedEval q r) F
  refine quadric_ext ?_ hF
  intro a ha b hb
  rw [LinearMap.add_apply,mixed_mul _ _ ha hb,mixed_mul _ _ ha hb,mixed_mul _ _ ha hb,
    linear_add _ _ ha,linear_add _ _ hb]
  ring

theorem mixed_smul (p q : Directions k) (c : k) {F : PlaneRing k} (hF : F ∈ Forms k 2) :
    mixedEval (c • p) q F = c • mixedEval p q F := by
  change mixedEval (c • p) q F = (c • mixedEval p q) F
  refine quadric_ext ?_ hF
  intro a ha b hb
  rw [LinearMap.smul_apply,mixed_mul _ _ ha hb,mixed_mul _ _ ha hb,smul_eq_mul,
    linear_smul _ _ ha,linear_smul _ _ hb]
  ring

theorem mixed_self (p : Directions k) {F : PlaneRing k} (hF : F ∈ Forms k 2) :
    mixedEval p p F = 2 * aeval p F := by
  have t : F ∈ Forms k 1 * Forms k 1 := (forms_product 1 1).ge hF
  refine Submodule.mul_induction_on t ?_ ?_
  · intro a ha b hb
    rw [mixed_mul _ _ ha hb,map_mul,two_mul]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,mul_add]

theorem quadratic_smul (x : Directions k) (c : k) {F : PlaneRing k}
    (hF : F ∈ Forms k 2) : aeval (c • x) F = c^2 * aeval x F := by
  have t : F ∈ Forms k 1 * Forms k 1 := (forms_product 1 1).ge hF
  refine Submodule.mul_induction_on t ?_ ?_
  · intro a ha b hb
    rw [map_mul,map_mul,linear_smul _ _ ha,linear_smul _ _ hb]
    ring
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,mul_add]

variable {W : Submodule k (PlaneRing k)}

def Diagonal (W : Submodule k (PlaneRing k)) (p q : Directions k) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ ∀ F ∈ W, mixedEval p q F = 0

theorem Diagonal.eval {p q : Directions k} (d : Diagonal W p q) (le : W ≤ Forms k 2)
    (s t : k) {F : PlaneRing k} (h : F ∈ W) :
    aeval (s • p + t • q) F = s^2 * aeval p F + t^2 * aeval q F := by
  have e : mixedEval (s • p) (t • q) F = 0 := by
    rw [mixed_smul _ _ _ (le h),mixed_sym p,mixed_smul _ _ _ (le h),mixed_sym q,
      d.2.2 _ h,smul_zero,smul_zero]
  rw [mixed_eval,quadratic_smul _ _ (le h),quadratic_smul _ _ (le h)] at e
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp e)).trans (add_comm _ _)

noncomputable def pairing (le : W ≤ Forms k 2) :
    Directions k →ₗ[k] Directions k →ₗ[k] Dual k W :=
  LinearMap.mk₂ k (fun p q => (mixedEval p q).comp W.subtype)
    (fun p q r => LinearMap.ext fun F => mixed_add p q r (le F.property))
    (fun c p q => LinearMap.ext fun F => mixed_smul p q c (le F.property))
    (fun p q r => LinearMap.ext fun F => by
      change mixedEval p (q+r) F.val = mixedEval p q F.val + mixedEval p r F.val
      rw [mixed_sym p (q+r),mixed_sym p q,mixed_sym p r,mixed_add _ _ _ (le F.property)])
    (fun c p q => LinearMap.ext fun F => by
      change mixedEval p (c • q) F.val = c • mixedEval p q F.val
      rw [mixed_sym p (c • q),mixed_sym p q,mixed_smul _ _ _ (le F.property)])

open SymmetricPencil

theorem polar_alternatives [IsAlgClosed k] [CharZero k]
    (le : W ≤ Forms k 2) (high : finrank k W ≤ 5) :
    (∃ p q : Directions k, Diagonal W p q) ∨
      (finrank k W = 5 ∧ ∃ a b c : Directions k, (Matrix.of ![a,b,c]).det ≠ 0 ∧
        ∀ F ∈ W, 2 * aeval a F = mixedEval b c F) := by
  letI : FiniteDimensional k W := Submodule.finiteDimensional_of_le le
  by_cases h : ∃ p q : Directions k, Diagonal W p q
  · exact Or.inl h
  right
  let β := pairing le
  have sym (p q) : β p q = β q p := LinearMap.ext fun _ => LinearMap.congr_fun (mixed_sym p q) _
  have avoid (p q) (z : β p q = 0) : p = 0 ∨ q = 0 := by
    by_contra! e
    exact h ⟨p,q,e.1,e.2,fun F hF => LinearMap.congr_fun z ⟨F,hF⟩⟩
  have low := values_rank β sym avoid
  have bound := (LinearMap.range (values β)).finrank_le
  rw [Subspace.dual_finrank_eq] at bound
  obtain ⟨a,b,c,d,eq⟩ := normal_relation β sym avoid (bound.trans high)
  refine ⟨le_antisymm high (low.trans bound),a,b,c,d,fun F hF => ?_⟩
  exact (mixed_self a (le hF)).symm.trans (LinearMap.congr_fun eq ⟨F,hF⟩)

end FanoThreefolds.PanelE.GenusSevenRecognition

end PolarAlternatives

section DiagonalLine

/-! Restriction to the line of an orthogonal pair. The two evaluations
on quadrics are independent, and three quartic evaluations are onto. -/

open MvPolynomial Module
universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Diagonal

variable {k : Type u} [Field k] [CharZero k] {W : Submodule k (PlaneRing k)}
    {p q : Directions k} (d : Diagonal W p q) (le : W ≤ Forms k 2) (free : FreeQuadrics W)

include d le free

theorem cancel (a b : k) (e : a • p + b • q = 0) : a = 0 ∧ b = 0 := by
  have left (F) (h : F ∈ W) : (a*2) * aeval p F = 0 := by
    let β := pairing le
    have s : β (a • p+b • q) p = β 0 p := congrArg (fun z => β z p) e
    rw [map_add,map_smul,map_smul,map_zero] at s
    have r := LinearMap.congr_fun s (⟨F,h⟩ : W)
    change a * mixedEval p p F + b * mixedEval q p F = 0 at r
    rwa [mixed_self _ (le h),mixed_sym q p,d.2.2 F h,mul_zero,add_zero,← mul_assoc] at r
  have right (F) (h : F ∈ W) : (b*2) * aeval q F = 0 := by
    let β := pairing le
    have s : β (a • p+b • q) q = β 0 q := congrArg (fun z => β z q) e
    rw [map_add,map_smul,map_smul,map_zero] at s
    have r := LinearMap.congr_fun s (⟨F,h⟩ : W)
    change a * mixedEval p q F + b * mixedEval q q F = 0 at r
    rwa [mixed_self _ (le h),d.2.2 F h,mul_zero,zero_add,← mul_assoc] at r
  constructor
  · by_contra a0
    exact d.1 (free p fun F h => (mul_eq_zero.mp (left F h)).resolve_left (mul_ne_zero a0 two_ne_zero))
  · by_contra b0
    exact d.2.1 (free q fun F h => (mul_eq_zero.mp (right F h)).resolve_left (mul_ne_zero b0 two_ne_zero))

omit le free in
theorem swap : Diagonal W q p := by
  refine ⟨d.2.1,d.1,fun F h => ?_⟩
  rw [mixed_sym]
  exact d.2.2 F h

theorem separated [IsAlgClosed k] :
    ∃ A ∈ W, aeval p A = 1 ∧ aeval q A = 0 := by
  have nonempty : ∃ H ∈ W, aeval q H ≠ 0 := by
    by_contra! h
    exact d.2.1 (free _ h)
  obtain ⟨H,hH,hq⟩ := nonempty
  let c := aeval p H / aeval q H
  have diff : ∃ G ∈ W, aeval p G ≠ c * aeval q G := by
    by_contra! h
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-c) zero_lt_two
    have van : (1:k) • p + t • q = 0 := by
      apply free
      intro F hF
      rw [d.eval le 1 t hF,h F hF,ht]
      ring
    exact one_ne_zero (d.cancel le free 1 t van).1
  obtain ⟨G,hG,ne⟩ := diff
  let B := G - (aeval q G / aeval q H) • H
  have hb : B ∈ W := W.sub_mem hG (W.smul_mem _ hH)
  have zero : aeval q B = 0 := by
    unfold B
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hq,sub_self]
  have nz : aeval p B ≠ 0 := by
    unfold B
    rw [map_sub,map_smul,smul_eq_mul]
    apply sub_ne_zero.mpr
    intro h
    apply ne
    rw [h]
    unfold c
    ring
  refine ⟨(aeval p B)⁻¹ • B,W.smul_mem _ hb,?_,?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
  · rw [map_smul,zero,smul_zero]

/-- All linear multiples of T have even restriction. Evaluate at opposite
parameters and use independence of the two vectors. -/
theorem all_multiples {T : PlaneRing k}
    (all : ∀ L ∈ Forms k 1, T * L ∈ W*W) (r : k) (nz : r ≠ 0) :
    aeval (p + r • q) T = 0 := by
  have eq (F) (hF : F ∈ W) : aeval (p + r • q) F = aeval (p + (-r) • q) F := by
    have pos := d.eval le 1 r hF
    have neg := d.eval le 1 (-r) hF
    rw [one_smul] at pos neg
    rw [pos,neg,neg_sq]
  have even (F) (h : F ∈ W*W) : aeval (p + r • q) F = aeval (p + (-r) • q) F := by
    refine Submodule.mul_induction_on h ?_ ?_
    · intro a ha b hb
      rw [map_mul,map_mul,eq a ha,eq b hb]
    · intro a b ha hb
      rw [map_add,map_add,ha,hb]
  let a := aeval (p + r • q) T
  let b := aeval (p + (-r) • q) T
  have van : (a-b) • p + (r*(a+b)) • q = 0 := by
    funext i
    have h := even _ (all (MvPolynomial.X i) (isHomogeneous_X k i))
    rw [map_mul,map_mul,aeval_X,aeval_X] at h
    change a * (p i + r * q i) = b * (p i + (-r) * q i) at h
    change (a-b)*p i + r*(a+b)*q i = 0
    exact (show (a-b)*p i + r*(a+b)*q i =
      a*(p i + r*q i) - b*(p i + (-r)*q i) by ring).trans (sub_eq_zero.mpr h)
  obtain ⟨u,v⟩ := d.cancel le free _ _ van
  have e := sub_eq_zero.mp u
  have t := (mul_eq_zero.mp v).resolve_left nz
  rw [← e,← two_mul] at t
  exact (mul_eq_zero.mp t).resolve_left two_ne_zero

omit d le free in
theorem interpolate (v : Fin 3 → k) : ∃ a b c : k,
    ∀ i : Fin 3, a + b * (![1,2,3] i : k)^2 + c * (![1,2,3] i : k)^4 = v i := by
  refine ⟨(15*v 0-6*v 1+v 2)/10,(-13*v 0+16*v 1-3*v 2)/24,
    (5*v 0-8*v 1+3*v 2)/120,?_⟩
  intro i
  fin_cases i <;> simp <;> ring

end FanoThreefolds.PanelE.GenusSevenRecognition.Diagonal

end DiagonalLine

section TripleExclusion

/-! If the double sections have no quadratic relation then a triple
section would contradict primitivity on a diagonal restriction line. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Frame

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {R : Type v} [CommRing R] [IsDomain R] [Algebra k R] {ρ : R →ₐ[k] k}
  (f : Frame ρ) {V : Submodule k R}

noncomputable def test (n : ℕ) (v : Directions k) : R →ₗ[k] k :=
  (aeval v).toLinearMap.comp (f.lead n)

theorem test_mul (p : Directions k) {m n : ℕ} {x y : R}
    (hx : x ∈ RingHom.ker ρ^n) (hy : y ∈ RingHom.ker ρ^m) :
    f.test (n+m) p (x*y) = f.test n p x * f.test m p y := by
  change aeval p (f.lead (n+m) (x*y)) = _
  exact (congrArg (aeval p) (f.lead_mul hx hy)).trans (map_mul _ _ _)

noncomputable def pairTest (p q : Directions k) : R →ₗ[k] Fin 2 → k :=
  LinearMap.pi ![f.test 2 p,f.test 2 q]

noncomputable def tripleTest (p q : Directions k) : R →ₗ[k] Fin 3 → k :=
  LinearMap.pi (fun i : Fin 3 => f.test 4 (p + (![1,2,3] i : k) • q))

variable (o : Orders V ρ) (free : FreeQuadrics (f.leading V 2))
    {p q : Directions k} (d : Diagonal (f.leading V 2) p q)

include d free in
theorem tests_onto :
    (orderSpace V ρ 2 * orderSpace V ρ 2).map (f.tripleTest p q) = ⊤ := by
  have le := f.leading_le V 2
  obtain ⟨_,⟨x,hx,rfl⟩,xp,xq⟩ := d.separated le free
  obtain ⟨_,⟨y,hy,rfl⟩,yq,yp⟩ := d.swap.separated le free
  have tx (r : k) : f.test 2 (p + r • q) x = 1 := by
    have h := d.eval le 1 r (F := f.lead 2 x) ⟨x,hx,rfl⟩
    rw [one_smul,xp,xq,one_pow,mul_one,mul_zero,add_zero] at h
    exact h
  have ty (r : k) : f.test 2 (p + r • q) y = r^2 := by
    have h := d.eval le 1 r (F := f.lead 2 y) ⟨y,hy,rfl⟩
    rw [one_smul,yp,yq,mul_zero,mul_one,zero_add] at h
    exact h
  rw [eq_top_iff]
  intro z _
  obtain ⟨a,b,c,h⟩ := Diagonal.interpolate z
  let P := orderSpace V ρ 2 * orderSpace V ρ 2
  refine ⟨a • (x*x) + b • (x*y) + c • (y*y),P.add_mem (P.add_mem
    (P.smul_mem a (Submodule.mul_mem_mul hx hx)) (P.smul_mem b (Submodule.mul_mem_mul hx hy)))
    (P.smul_mem c (Submodule.mul_mem_mul hy hy)),?_⟩
  funext i
  let r := (![1,2,3] i : k)
  change f.test (2+2) (p + r • q) _ = z i
  rw [map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    f.test_mul _ hx.2 hx.2,f.test_mul _ hx.2 hy.2,f.test_mul _ hy.2 hy.2,tx,ty]
  exact (show a*(1*1) + b*(1*r^2) + c*(r^2*r^2) = a + b*r^2 + c*r^4 by ring).trans (h i)

include o d free in
theorem triple_impossible
    (rank : 15 ≤ finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R))
    {t : R} (ht : t ∈ orderSpace V ρ 3) (nz : t ≠ 0) : False := by
  letI := o.finite
  letI := finite_orderSpace V ρ 2
  let U := orderSpace V ρ 2
  let K := U ⊓ LinearMap.ker (f.pairTest p q)
  let J := U*U ⊓ LinearMap.ker (f.tripleTest p q)
  letI : FiniteDimensional k (U*U : Submodule k R) := finite_product
  letI : FiniteDimensional k J := Submodule.finiteDimensional_of_le
    (show J ≤ U*U from inf_le_left)
  have au := orderSpace_le V ρ 1
  have ua := orderSpace_anti V ρ (by decide : 1 ≤ 2)
  have a := order_one_rank V ρ o.one
  rw [o.dim] at a
  have dimK : 3 ≤ finrank k K := by
    have eq := rank_split U (f.pairTest p q)
    have b := (U.map (f.pairTest p q)).finrank_le
    rw [finrank_fin_fun] at b
    have du : finrank k U = 5 := o.dim_second
    unfold K
    omega
  have dimJ : finrank k J ≤ 12 := by
    have eq := rank_split (U*U) (f.tripleTest p q)
    have onto : (U*U).map (f.tripleTest p q) = ⊤ := f.tests_onto free d
    rw [onto,finrank_top,finrank_fin_fun] at eq
    have high : finrank k (U*U : Submodule k R) ≤ 15 := by
      change finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R) ≤ 15
      rw [f.full_square o free rank]
      exact f.fourth_bound o free
    unfold J
    omega
  refine primitive_pencil (J := J) (K := K) (U := U)
    o.primitive au ua inf_le_left (by omega) o.dim_second dimK dimJ
    (orderSpace_anti V ρ (by decide : 2 ≤ 3) ht) nz ?_ ?_
  · intro x hx y hy
    refine ⟨Submodule.mul_mem_mul hx.1 hy,LinearMap.mem_ker.mpr ?_⟩
    have eq : f.pairTest p q x = 0 := hx.2
    have xp : aeval p (f.lead 2 x) = 0 := congrFun eq 0
    have xq : aeval q (f.lead 2 x) = 0 := congrFun eq 1
    funext i
    let r := (![1,2,3] i : k)
    have ev := d.eval (f.leading_le V 2) 1 r (F := f.lead 2 x) ⟨x,hx.1,rfl⟩
    rw [one_smul,xp,xq,mul_zero,mul_zero,add_zero] at ev
    change f.test (2+2) (p + r • q) (x*y) = 0
    rw [f.test_mul _ hx.1.2 hy.2,show f.test 2 (p + r • q) x = 0 from ev,zero_mul]
  · intro x hx
    refine ⟨f.triple_division o free rank ht hx,LinearMap.mem_ker.mpr ?_⟩
    funext i
    let r := (![1,2,3] i : k)
    have nr : r ≠ 0 := by unfold r; fin_cases i <;> norm_num
    have ev : f.test 3 (p + r • q) t = 0 :=
      d.all_multiples (f.leading_le V 2) free
        (fun _ hl => f.triple_multiples o free rank ht hl) r nr
    change f.test (3+1) (p + r • q) (t*x) = 0
    rw [f.test_mul _ ht.2 hx.2,ev,zero_mul]

include o free in
theorem rank_five_of_full_square
    (rank : 15 ≤ finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R)) :
    finrank k (f.leading V 2) = 5 := by
  rcases f.leading_second_rank o with small | high
  · letI := o.finite
    have e := f.leading_rank V 2
    rw [small,o.dim_second] at e
    change 4 + finrank k (orderSpace V ρ 3) = 5 at e
    have pos : 0 < finrank k (orderSpace V ρ 3) := by omega
    letI : Nontrivial (orderSpace V ρ 3) := Module.nontrivial_of_finrank_pos pos
    obtain ⟨t,nt⟩ := exists_ne (0 : orderSpace V ρ 3)
    rcases polar_alternatives (f.leading_le V 2) (by omega) with ⟨p,q,h⟩ | ⟨high,_⟩
    · exact (f.triple_impossible o free h rank t.property
        (fun eq => nt (Subtype.ext eq))).elim
    · exact high
  · exact high

end FanoThreefolds.PanelE.GenusSevenRecognition.Frame

end TripleExclusion

section BinaryPlane

/-! In a four-dimensional system with no common zero, a grid of
products is necessarily the full quadratic system in two variables. -/

open MvPolynomial Module
universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k]

private theorem nonzero_kernel {E F : Type*} [AddCommGroup E] [Module k E]
    [AddCommGroup F] [Module k F] [Module.Finite k E] [Module.Finite k F]
    (f : E →ₗ[k] F) (h : finrank k F < finrank k E) :
    ∃ x : E, x ≠ 0 ∧ f x = 0 := by
  have low : 0 < finrank k (LinearMap.ker f) := by
    have a := f.finrank_range_add_finrank_ker
    have b := (LinearMap.range f).finrank_le
    omega
  letI := Module.nontrivial_of_finrank_pos low
  obtain ⟨x,hx⟩ := exists_ne (0 : LinearMap.ker f)
  exact ⟨x.val,fun e => hx (Subtype.ext e),x.property⟩

noncomputable def evalLine (a : Forms k 1) : Directions k →ₗ[k] k where
  toFun p := aeval p a.val
  map_add' p q := linear_add p q a.property
  map_smul' c p := linear_smul p c a.property

theorem meet_lines {x y : PlaneRing k} (hx : x ∈ Forms k 1) (hy : y ∈ Forms k 1) :
    ∃ p : Directions k, p ≠ 0 ∧ aeval p x = 0 ∧ aeval p y = 0 := by
  let f := (evalLine (⟨x,hx⟩ : Forms k 1)).prod (evalLine ⟨y,hy⟩)
  obtain ⟨p,ne,h⟩ := nonzero_kernel f (by
    rw [Module.finrank_prod,Module.finrank_self,Module.finrank_fin_fun]
    decide)
  exact ⟨p,ne,congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem span_pair_rank {A : Type*} [AddCommGroup A] [Module k A]
    {z t : A} (nz : z ≠ 0) (out : t ∉ Submodule.span k {z}) :
    finrank k (Submodule.span k {t,z}) = 2 := by
  have ind : LinearIndependent k ![t,z] := linearIndependent_fin2.mpr
    ⟨nz,fun r eq => out (Submodule.mem_span_singleton.mpr ⟨r,eq⟩)⟩
  have rank := finrank_span_eq_card ind
  rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at rank
  exact rank

theorem not_reverse {A : Type*} [AddCommGroup A] [Module k A]
    {x y : A} (nx : x ≠ 0) (ny : y ∉ Submodule.span k {x}) :
    x ∉ Submodule.span k {y} := by
  intro h
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp h
  have nc : c ≠ 0 := fun u => nx (by rw [← e,u,zero_smul])
  exact ny (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← e,inv_smul_smul₀ nc]⟩)

private theorem pencil_multiple {U : Submodule k (PlaneRing k)} (sub : U ≤ Forms k 1)
    {x y a b : PlaneRing k} (hx : x ∈ Forms k 1) (hy : y ∈ Forms k 1)
    (nx : x ≠ 0) (ny : y ∉ Submodule.span k {x})
    (hb : b ∈ U) (nb : b ≠ 0) (e : x*a = y*b) : x ∈ U := by
  have dvd := (prime_line x hx nx).dvd_or_dvd (show x ∣ y*b from ⟨a,e.symm⟩)
  have hit := dvd.resolve_left (fun h => ny (scalar_of_dvd hx hy nx h))
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (scalar_of_dvd hx (sub hb) nx hit)
  have nz : c ≠ 0 := fun h => nb (by rw [h,zero_smul])
  exact (U.smul_mem_iff nz).mp hb

def BinaryPlane (W : Submodule k (PlaneRing k)) (x y : PlaneRing k) : Prop :=
  x ∈ Forms k 1 ∧ y ∈ Forms k 1 ∧ x ≠ 0 ∧ y ∉ Submodule.span k {x} ∧
    x*x ∈ W ∧ x*y ∈ W ∧ y*y ∈ W

private theorem plane_mul_rank (U : Submodule k (PlaneRing k)) {t : PlaneRing k} (nz : t ≠ 0) :
    finrank k (U.map (LinearMap.mulLeft k t)) = finrank k U := by
  let f := (LinearMap.mulLeft k t).domRestrict U
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (mul_left_cancel₀ nz h)
  have e := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at e
  exact e

theorem binary_of_grid {W : Submodule k (PlaneRing k)} (free : FreeQuadrics W)
    [CharZero k] (dim : finrank k W = 4) (grid : Grid W) :
    ∃ x y, BinaryPlane W x y := by
  obtain ⟨x,hx,y,hy,z,hz,t,ht,nx,ny,nz,nt,xz,xt,yz,yt⟩ := grid
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [dim]; decide)
  obtain ⟨p,hp,px,py⟩ := meet_lines hx hy
  let U := Submodule.span k {t,z}
  have du : finrank k U = 2 := span_pair_rank nz nt
  letI : FiniteDimensional k U := Module.finite_of_finrank_pos (by rw [du]; decide)
  have sub : U ≤ Forms k 1 := by
    intro r hr
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hr
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ht) (Submodule.smul_mem _ _ hz)
  let X := U.map (LinearMap.mulLeft k x)
  let Y := U.map (LinearMap.mulLeft k y)
  have xm (r) (hr : r ∈ U) : x*r ∈ W := by
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hr
    rw [mul_add,mul_smul_comm,mul_smul_comm]
    exact W.add_mem (W.smul_mem _ xt) (W.smul_mem _ xz)
  have ym (r) (hr : r ∈ U) : y*r ∈ W := by
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hr
    rw [mul_add,mul_smul_comm,mul_smul_comm]
    exact W.add_mem (W.smul_mem _ yt) (W.smul_mem _ yz)
  have inc : X ⊔ Y ≤ W := by
    apply sup_le
    · rintro _ ⟨a,ha,rfl⟩
      exact xm a ha
    · rintro _ ⟨a,ha,rfl⟩
      exact ym a ha
  have proper : X ⊔ Y < W := by
    refine lt_of_le_of_ne inc ?_
    intro eq
    apply hp
    apply free
    intro F hF
    obtain ⟨_,⟨a,_,rfl⟩,_,⟨b,_,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (eq.ge hF)
    change aeval p (x*a + y*b) = 0
    rw [map_add,map_mul,map_mul,px,py,zero_mul,zero_mul,zero_add]
  have y0 : y ≠ 0 := fun h => ny (by rw [h]; exact Submodule.zero_mem _)
  have dx : finrank k X = 2 := (plane_mul_rank U nx).trans du
  have dy : finrank k Y = 2 := (plane_mul_rank U y0).trans du
  have d := Submodule.finrank_lt_finrank_of_lt proper
  have sum := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [dim] at d
  rw [dx,dy] at sum
  have pos : 0 < finrank k ↥(X ⊓ Y) := by omega
  letI : Nontrivial ↥(X ⊓ Y) := Module.nontrivial_of_finrank_pos pos
  obtain ⟨w,nw⟩ := exists_ne (0 : ↥(X ⊓ Y))
  have ne : w.val ≠ 0 := fun h => nw (Subtype.ext h)
  obtain ⟨a,ha,ea⟩ := w.property.1
  obtain ⟨b,hb,eb⟩ := w.property.2
  have na : a ≠ 0 := fun h => ne (ea.symm.trans (by rw [h,map_zero]))
  have nb : b ≠ 0 := fun h => ne (eb.symm.trans (by rw [h,map_zero]))
  have e : x*a = y*b := ea.trans eb.symm
  have xu := pencil_multiple sub hx hy nx ny hb nb e
  have yu := pencil_multiple sub hy hx y0 (not_reverse nx ny) ha na e.symm
  exact ⟨x,y,hx,hy,nx,ny,xm _ xu,xm _ yu,ym _ yu⟩

end FanoThreefolds.PanelE.GenusSevenRecognition

end BinaryPlane

section BinaryRanks

/-! Ranks of the binary subsystem and its square, computed by the
translations along its omitted direction. -/

open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] [CharZero k]

theorem eval_zero (F : PlaneRing k) (h : ∀ p : Directions k, aeval p F = 0) : F = 0 :=
  MvPolynomial.funext fun p => (h p).trans (map_zero (eval p)).symm

theorem binary_power {x y : PlaneRing k} (hx : x ∈ Forms k 1) (hy : y ∈ Forms k 1)
    (nx : x ≠ 0) (ny : y ∉ Submodule.span k {x}) (n : ℕ) :
    n+1 ≤ finrank k ((Submodule.span k {x,y}) ^ n : Submodule k (PlaneRing k)) := by
  let P := Submodule.span k {x,y}
  have fx : x ∈ P := Submodule.subset_span (by simp)
  have fy : y ∈ P := Submodule.subset_span (by simp)
  have fg : P.FG := Submodule.fg_span (by simp : ({x,y} : Set (PlaneRing k)).Finite)
  change n+1 ≤ finrank k (P^n : Submodule k (PlaneRing k))
  induction n with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span,finrank_span_singleton (one_ne_zero : (1:PlaneRing k) ≠ 0)] <;> decide
  | succ n ih =>
    letI : FiniteDimensional k (P^(n+1) : Submodule k (PlaneRing k)) := Module.Finite.iff_fg.mpr (fg.pow _)
    have strict : (P^n).map (LinearMap.mulLeft k x) < P^(n+1) := by
      refine lt_of_le_of_ne ?_ ?_
      · rintro _ ⟨z,hz,rfl⟩
        rw [pow_succ']
        exact Submodule.mul_mem_mul fx hz
      · intro eq
        obtain ⟨a,_,ha⟩ := eq.ge (P.pow_mem_pow fy (n+1))
        have dv : x ∣ y^(n+1) := ⟨a,ha.symm⟩
        exact ny (scalar_of_dvd hx hy nx ((prime_line x hx nx).dvd_of_dvd_pow dv))
    have lt := Submodule.finrank_lt_finrank_of_lt strict
    rw [plane_mul_rank _ nx] at lt
    omega

namespace BinaryPlane

variable {W : Submodule k (PlaneRing k)} {x y : PlaneRing k} {p : Directions k}
    (b : BinaryPlane W x y) (free : FreeQuadrics W)
    (rank : finrank k W = 4)
    (np : p ≠ 0) (px : aeval p x = 0) (py : aeval p y = 0)

theorem square_span (x y : PlaneRing k) :
    (Submodule.span k {x,y})^2 = Submodule.span k {x*x,x*y,y*y} := by
  let P := Submodule.span k {x,y}
  let S := Submodule.span k {x*x,x*y,y*y}
  rw [pow_two]
  refine le_antisymm (Submodule.mul_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro a ha c hc
    obtain ⟨u,v,rfl⟩ := Submodule.mem_span_pair.mp ha
    obtain ⟨r,s,rfl⟩ := Submodule.mem_span_pair.mp hc
    have m₁ : x*x ∈ S := Submodule.subset_span (by simp)
    have m₂ : x*y ∈ S := Submodule.subset_span (by simp)
    have m₃ : y*y ∈ S := Submodule.subset_span (by simp)
    rw [add_mul,mul_add,mul_add]
    simp only [smul_mul_assoc,mul_smul_comm]
    rw [mul_comm y x]
    exact S.add_mem (S.add_mem (S.smul_mem _ (S.smul_mem _ m₁)) (S.smul_mem _ (S.smul_mem _ m₂)))
      (S.add_mem (S.smul_mem _ (S.smul_mem _ m₂)) (S.smul_mem _ (S.smul_mem _ m₃)))
  · have mx : x ∈ P := Submodule.subset_span (by simp)
    have my : y ∈ P := Submodule.subset_span (by simp)
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact Submodule.mul_mem_mul mx mx
    · exact Submodule.mul_mem_mul mx my
    · exact Submodule.mul_mem_mul my my

include b in
theorem square_le : (Submodule.span k {x,y})^2 ≤ W := by
  rw [square_span,Submodule.span_le]
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl
  · exact b.2.2.2.2.1
  · exact b.2.2.2.2.2.1
  · exact b.2.2.2.2.2.2

include px py in
theorem vanish {Q : PlaneRing k} (h : Q ∈ (Submodule.span k {x,y})^2) : aeval p Q = 0 := by
  rw [square_span] at h
  obtain ⟨a,c,d,rfl⟩ := Submodule.mem_span_triple.mp h
  simp only [map_add,map_smul,map_mul,px,py,zero_mul,smul_zero,add_zero]

include b px py in
theorem fixed {Q : PlaneRing k} (h : Q ∈ (Submodule.span k {x,y})^2) (z : Directions k) (r : k) :
    aeval (z + r • p) Q = aeval z Q := by
  have tx : aeval (z + r • p) x = aeval z x := by
    rw [linear_add _ _ b.1,linear_smul _ _ b.1,px,mul_zero,add_zero]
  have ty : aeval (z + r • p) y = aeval z y := by
    rw [linear_add _ _ b.2.1,linear_smul _ _ b.2.1,py,mul_zero,add_zero]
  rw [square_span] at h
  obtain ⟨a,c,d,rfl⟩ := Submodule.mem_span_triple.mp h
  simp only [map_add,map_smul,map_mul,tx,ty]

include b free rank np px py in
theorem kernel :
    (Submodule.span k {x,y})^2 = W ⊓ LinearMap.ker (aeval p : PlaneRing k →ₐ[k] k).toLinearMap := by
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [rank]; decide)
  let K := W ⊓ LinearMap.ker (aeval p : PlaneRing k →ₐ[k] k).toLinearMap
  letI : FiniteDimensional k K := Submodule.finiteDimensional_of_le
    (show K ≤ W from inf_le_left)
  have sub : (Submodule.span k {x,y})^2 ≤ K :=
    fun _ h => ⟨b.square_le h,vanish px py h⟩
  have strict : K < W := lt_of_le_of_ne inf_le_left fun h =>
    np (free _ fun _ hw => (h.ge hw).2)
  have low := binary_power b.1 b.2.1 b.2.2.1 b.2.2.2.1 2
  have high := Submodule.finrank_lt_finrank_of_lt strict
  rw [rank] at high
  have bound : finrank k K ≤ 3 := by omega
  exact Submodule.eq_of_le_of_finrank_le sub (bound.trans low)

end BinaryPlane
end FanoThreefolds.PanelE.GenusSevenRecognition

end BinaryRanks

section BinaryQuartics

/-! Nine quartic products and the reflection in the omitted direction. -/

open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] [CharZero k]
    {W : Submodule k (PlaneRing k)} {x y : PlaneRing k} {p : Directions k}

theorem quadratic_translate {C : PlaneRing k} (hC : C ∈ Forms k 2)
    (z p : Directions k) (r : k) :
    aeval (z + r • p) C =
      aeval z C + r * mixedEval p z C + r^2 * aeval p C := by
  have e := mixed_smul p z r hC
  rw [mixed_eval,add_comm (r • p),quadratic_smul _ _ hC,smul_eq_mul] at e
  linear_combination e

theorem fixed_product {V : Submodule k (PlaneRing k)} {a b : Directions k}
    (e : ∀ F ∈ V, aeval a F = aeval b F)
    {Z : PlaneRing k} (hZ : Z ∈ V * V) : aeval a Z = aeval b Z := by
  refine Submodule.mul_induction_on hZ ?_ ?_
  · intro f hf g hg
    rw [map_mul,map_mul,e f hf,e g hg]
  · intro f g ef eg
    rw [map_add,map_add,ef,eg]

theorem direct_rank {R : Type*} [AddCommGroup R] [Module k R]
    {U V Q : Submodule k R} [FiniteDimensional k Q] (hu : U ≤ Q) (hv : V ≤ Q)
    (dis : ∀ z ∈ U, z ∈ V → z = 0) :
    finrank k U + finrank k V ≤ finrank k Q := by
  letI := Submodule.finiteDimensional_of_le hu
  letI := Submodule.finiteDimensional_of_le hv
  have z : U ⊓ V = ⊥ := bot_unique (fun z h => show z = 0 from dis z h.1 h.2)
  have e := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [z,finrank_bot,add_zero] at e
  exact e.ge.trans (Submodule.finrank_mono (sup_le hu hv))

namespace BinaryPlane

variable (b : BinaryPlane W x y) (free : FreeQuadrics W)
    (rank : finrank k W = 4) (sub : W ≤ Forms k 2)
    (np : p ≠ 0) (px : aeval p x = 0) (py : aeval p y = 0)

include b free rank sub np px py in
theorem quartics : 9 ≤ finrank k (W*W : Submodule k (PlaneRing k)) := by
  let P := Submodule.span k {x,y}
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [rank]; decide)
  letI := finite_product (V := W) (U := W)
  obtain ⟨C,hC,nC⟩ : ∃ C ∈ W, aeval p C ≠ 0 := by
    by_contra! h
    exact np (free _ h)
  have nz : C ≠ 0 := fun h => nC (by rw [h,map_zero])
  have in₁ : P^4 ≤ W*W := by
    rw [show 4 = (2:ℕ)+2 from rfl,pow_add]
    exact Submodule.mul_le.mpr fun _ h _ h' => Submodule.mul_mem_mul (b.square_le h) (b.square_le h')
  have in₂ : W.map (LinearMap.mulLeft k C) ≤ W*W := by
    rintro _ ⟨z,hz,rfl⟩
    exact Submodule.mul_mem_mul hC hz
  have e4 : P^4 = P^2 * P^2 := pow_add _ 2 2
  have dis : ∀ Z ∈ P^4, Z ∈ W.map (LinearMap.mulLeft k C) → Z = 0 := by
    rintro _ hZ ⟨Q,hQ,rfl⟩
    change C*Q ∈ P^4 at hZ
    rw [e4] at hZ
    have ev : aeval p (C*Q) = 0 := by
      refine Submodule.mul_induction_on hZ ?_ ?_
      · intro a ha d hd
        rw [map_mul,vanish px py ha,zero_mul]
      · intro a d ea ed
        rw [map_add,ea,ed,add_zero]
    rw [map_mul] at ev
    have q : Q ∈ P^2 := (b.kernel free rank np px py).ge
      ⟨hQ,(mul_eq_zero.mp ev).resolve_left nC⟩
    have zero : Q = 0 := by
      apply eval_zero
      intro z
      have eq (r : k) :
          (aeval z C + r * mixedEval p z C + r^2 * aeval p C) * aeval z Q =
            aeval z C * aeval z Q := by
        have h := fixed_product (V := P^2) (a := z + r • p) (b := z)
          (fun _ h => b.fixed px py h z r) hZ
        rwa [map_mul,map_mul,b.fixed px py q z r,quadratic_translate (sub hC)] at h
      have hp : (2 * aeval p C) * aeval z Q = 0 := by
        linear_combination eq 1 + eq (-1)
      exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero two_ne_zero nC)
    rw [zero,map_zero]
  have d := direct_rank in₁ in₂ dis
  rw [plane_mul_rank W nz,rank] at d
  have low : 5 ≤ finrank k (P^4 : Submodule k (PlaneRing k)) :=
    binary_power b.1 b.2.1 b.2.2.1 b.2.2.2.1 4
  exact (Nat.add_le_add low (le_refl 4)).trans d

include b free rank sub np px py in
theorem reflection {S l : PlaneRing k} (hS : S ∈ W) (nS : aeval p S ≠ 0)
    (hl : l ∈ Forms k 1) (reading : ∀ z, aeval z l = mixedEval p z S)
    (z : Directions k) :
    ∃ v : Directions k, aeval v x = aeval z x ∧ aeval v y = aeval z y ∧
      aeval v l = -aeval z l ∧ ∀ F ∈ W, aeval v F = aeval z F := by
  let c := -aeval z l / aeval p S
  let v := z + c • p
  have root : c * aeval p S = -aeval z l := div_mul_cancel₀ _ nS
  have fix : aeval v S = aeval z S := by
    dsimp only [v]
    rw [quadratic_translate (sub hS),← reading z]
    linear_combination c * root
  refine ⟨v,?_,?_,?_,?_⟩
  · dsimp only [v]
    rw [linear_add _ _ b.1,linear_smul _ _ b.1,px,mul_zero,add_zero]
  · dsimp only [v]
    rw [linear_add _ _ b.2.1,linear_smul _ _ b.2.1,py,mul_zero,add_zero]
  · dsimp only [v]
    rw [linear_add _ _ hl,linear_smul _ _ hl,reading p,mixed_self _ (sub hS)]
    linear_combination 2 * root
  · intro F hF
    let d := aeval p F / aeval p S
    have m : F - d • S ∈ (Submodule.span k {x,y})^2 := by
      apply (b.kernel free rank np px py).ge
      refine ⟨W.sub_mem hF (W.smul_mem _ hS),?_⟩
      change aeval p (F - d • S) = 0
      rw [map_sub,map_smul,smul_eq_mul,show d * aeval p S = _ from
        div_mul_cancel₀ (aeval p F) nS,sub_self]
    have a : aeval v (F - d • S) = aeval z (F - d • S) := b.fixed px py m z c
    rw [map_sub,map_sub,map_smul,map_smul,fix] at a
    linear_combination a

include b free rank sub np px py in
theorem reflection_bound {S l T : PlaneRing k} (hS : S ∈ W) (nS : aeval p S ≠ 0)
    (hl : l ∈ Forms k 1) (reading : ∀ z, aeval z l = mixedEval p z S)
    (nT : T ≠ 0) (tl : T*l ∈ W*W)
    {Q : Submodule k (PlaneRing k)} [FiniteDimensional k Q]
    (inc : W*W ≤ Q) (mult : ∀ r ∈ Forms k 1, T*r ∈ Q) :
    11 ≤ finrank k Q := by
  let P := Submodule.span k {y,x}
  have dim : finrank k P = 2 := span_pair_rank b.2.2.1 b.2.2.2.1
  have low := b.quartics free rank sub np px py
  have lines : P.map (LinearMap.mulLeft k T) ≤ Q := by
    rintro _ ⟨r,hr,rfl⟩
    apply mult
    obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hr
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ b.2.1) (Submodule.smul_mem _ _ b.1)
  have dis : ∀ F ∈ P.map (LinearMap.mulLeft k T), F ∈ W*W → F = 0 := by
    rintro _ ⟨r,hr,rfl⟩ m
    change T*r ∈ W*W at m
    have nl : l ≠ 0 := by
      intro z
      have e := reading p
      rw [z,map_zero,mixed_self p (sub hS)] at e
      exact mul_ne_zero two_ne_zero nS e.symm
    have eq : T*l*r = 0 := by
      apply eval_zero
      intro z
      obtain ⟨v,vx,vy,vl,all⟩ := b.reflection free rank sub np px py hS nS hl reading z
      have vr : aeval v r = aeval z r := by
        obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hr
        rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,vx,vy]
      have a := fixed_product all m
      have d := fixed_product all tl
      rw [map_mul,map_mul,vr] at a
      rw [map_mul,map_mul,vl] at d
      rw [map_mul,map_mul]
      have twice : 2 * (aeval z T * aeval z l * aeval z r) = 0 := by
        linear_combination -aeval z l * a - aeval z r * d
      exact (mul_eq_zero.mp twice).resolve_left two_ne_zero
    have e := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero nT nl)
    rw [e,map_zero]
  have d := direct_rank lines inc dis
  rw [plane_mul_rank P nT,dim] at d
  exact (Nat.add_le_add (le_refl 2) low).trans d

end BinaryPlane
end FanoThreefolds.PanelE.GenusSevenRecognition

end BinaryQuartics
