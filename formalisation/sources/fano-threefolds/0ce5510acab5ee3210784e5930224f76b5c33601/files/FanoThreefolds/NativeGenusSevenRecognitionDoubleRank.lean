import FanoThreefolds.NativeGenusSevenRecognitionRankFour
import FanoThreefolds.NativeGenusSevenRecognitionCubicProducts

section BinaryLift

/-! Lift the binary-square identity across the single cubic kernel.
Its correction has to be nonzero in the omitted direction. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Frame

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]
    {ρ : R →ₐ[k] k} {V : Submodule k R}
    (f : Frame ρ) (o : Orders V ρ)

include o in
theorem quartic_kernel {t : R} (ht : t ∈ orderSpace V ρ 3) (nz : t ≠ 0)
    (small : finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R) ≤ 14)
    (low : 9 ≤ finrank k (f.leading V 2 * f.leading V 2 : Submodule k (PlaneRing k))) :
    (orderSpace V ρ 2).map (LinearMap.mulLeft k t) =
      (orderSpace V ρ 2 * orderSpace V ρ 2) ⊓ LinearMap.ker (f.lead 4) := by
  let U := orderSpace V ρ 2
  letI := o.finite
  letI : FiniteDimensional k U := finite_orderSpace V ρ 2
  letI := finite_product (V := U) (U := U)
  letI : FiniteDimensional k (U*U ⊓ LinearMap.ker (f.lead 4) : Submodule k R) :=
    Submodule.finiteDimensional_of_le (show U*U ⊓ LinearMap.ker (f.lead 4) ≤ U*U from inf_le_left)
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨Submodule.mul_mem_mul (orderSpace_anti V ρ (by decide : 2 ≤ 3) ht) hx,
      f.lead_high 4 (order_mul ht hx).2⟩
  · rw [mul_image_rank _ nz,o.dim_second]
    have r := rank_split (U*U) (f.lead (2+2))
    rw [show (U*U).map (f.lead (2+2)) = _ from f.leading_exact_product V V 2 2] at r
    change finrank k (U*U ⊓ LinearMap.ker (f.lead (2+2)) : Submodule k R) ≤ 5
    change finrank k (U*U : Submodule k R) ≤ 14 at small
    omega

private theorem split_pair (p q : k) : ∃ a d : k, a+d = p ∧ a*d = q := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p^2-4*q) zero_lt_two
  refine ⟨(p+a)/2,(p-a)/2,by ring,?_⟩
  linear_combination (-1/4 : k) * ha

private theorem complete_product {u v w t : R} {α β γ δ : k}
    (rel : u*w-v*v+t*(α • u + β • v + γ • w + δ • t) = 0) :
    ∃ r d : k, (u+γ • t)*(w+α • t) = (v+r • t)*(v+d • t) := by
  obtain ⟨r,d,add,mul⟩ := split_pair (-β) (γ*α-δ)
  refine ⟨r,d,?_⟩
  have a := congrArg (algebraMap k R) add
  have m := congrArg (algebraMap k R) mul
  rw [map_add,map_neg] at a
  rw [map_mul,map_sub,map_mul] at m
  simp only [Algebra.smul_def] at rel ⊢
  linear_combination rel - v*t*a - t^2*m

include o in
theorem correction_nonzero {u v w s t : R}
    (hu : u ∈ orderSpace V ρ 2) (hv : v ∈ orderSpace V ρ 2)
    (hw : w ∈ orderSpace V ρ 2) (hs : s ∈ orderSpace V ρ 2)
    (ht : t ∈ orderSpace V ρ 3) (nt : t ≠ 0)
    (rel : u*w-v*v+t*s = 0) {x y : PlaneRing k}
    (b : BinaryPlane (f.leading V 2) x y)
    (eu : f.lead 2 u = x*x) (ev : f.lead 2 v = x*y) (ew : f.lead 2 w = y*y) :
    f.lead 2 s ∉ (Submodule.span k {x,y})^2 := by
  intro mem
  rw [BinaryPlane.square_span] at mem
  obtain ⟨α,β,γ,h⟩ := Submodule.mem_span_triple.mp mem
  let z := α • u + β • v + γ • w
  have z2 : z ∈ orderSpace V ρ 2 := by
    let U := orderSpace V ρ 2
    exact U.add_mem (U.add_mem (U.smul_mem _ hu) (U.smul_mem _ hv)) (U.smul_mem _ hw)
  have sz := (orderSpace V ρ 2).sub_mem hs z2
  have lead : f.lead 2 (s-z) = 0 := by
    simp only [z,map_sub,map_add,map_smul,eu,ev,ew,h,sub_self]
  have sz3 : s-z ∈ orderSpace V ρ 3 := ⟨sz.1,(f.lead_eq_zero_iff sz.2).mp lead⟩
  letI := o.finite
  letI := finite_orderSpace V ρ 3
  have eq : Submodule.span k {t} = orderSpace V ρ 3 := by
    refine Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ht) ?_
    rw [finrank_span_singleton nt]
    exact o.third
  obtain ⟨δ,hδ⟩ := Submodule.mem_span_singleton.mp (eq.ge sz3)
  have se : s = z + δ • t := by rw [hδ]; abel
  rw [se] at rel
  obtain ⟨r,d,prod⟩ := complete_product (α := α) (β := β) (γ := γ) (δ := δ) rel
  have tz : f.lead 2 t = 0 := f.lead_high 2 ht.2
  have lc : f.lead 2 (u + γ • t) = x*x := by simp only [map_add,map_smul,tz,eu,smul_zero,add_zero]
  have ne : u + γ • t ≠ 0 := by
    intro h
    rw [h,map_zero] at lc
    exact mul_ne_zero b.2.2.1 b.2.2.1 lc.symm
  have out (c : k) : v + c • t ∉ Submodule.span k {u + γ • t} := by
    intro hin
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hin
    have e := congrArg (f.lead 2) ha
    rw [map_smul,lc,map_add,map_smul,tz,smul_zero,add_zero,ev,← mul_smul_comm] at e
    exact b.2.2.2.1 (Submodule.mem_span_singleton.mpr ⟨a,mul_left_cancel₀ b.2.2.1 e⟩)
  exact out d (o.primitive.line (V.add_mem hu.1 (V.smul_mem _ ht.1))
    (V.add_mem hv.1 (V.smul_mem _ ht.1)) ne (out r)
    (V.add_mem hw.1 (V.smul_mem _ ht.1)) (V.add_mem hv.1 (V.smul_mem _ ht.1)) prod)

end FanoThreefolds.PanelE.GenusSevenRecognition.Frame

end BinaryLift

section BinaryExclusion

/-! The variation of quadrics rules out the final rank-four possibility. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Frame

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]
    {ρ : R →ₐ[k] k} {V : Submodule k R}
    (f : Frame ρ) (o : Orders V ρ) (free : FreeQuadrics (f.leading V 2))

theorem partial_mixed (p z : Directions k) {Q : PlaneRing k} (hQ : Q ∈ Forms k 2) :
    aeval z (f.partialForm (f.fieldAt p) Q) = mixedEval p z Q := by
  have h : Q ∈ Forms k 1 * Forms k 1 := (forms_product 1 1).ge hQ
  refine Submodule.mul_induction_on h ?_ ?_
  · intro a ha b hb
    rw [f.partial_at_mul p ha hb,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      mixed_mul p z ha hb,mul_comm (aeval p b)]
  · intro a d ha hd
    rw [map_add,map_add,map_add,ha,hd]

set_option maxHeartbeats 600000 in
include o free in
theorem binary_exclusion (rank : finrank k (f.leading V 2) = 4)
    {t : R} (ht : t ∈ orderSpace V ρ 3) (nt : t ≠ 0)
    (small : finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R) ≤ 14)
    {x y : PlaneRing k} (b : BinaryPlane (f.leading V 2) x y) : False := by
  obtain ⟨p,np,px,py⟩ := meet_lines b.1 b.2.1
  have low := b.quartics free rank (f.leading_le V 2) np px py
  obtain ⟨u,hu,eu⟩ := b.2.2.2.2.1
  obtain ⟨v,hv,ev⟩ := b.2.2.2.2.2.1
  obtain ⟨w,hw,ew⟩ := b.2.2.2.2.2.2
  let U := orderSpace V ρ 2
  have hit : v*v-u*w ∈ (U*U) ⊓ LinearMap.ker (f.lead 4) := by
    refine ⟨(U*U).sub_mem (Submodule.mul_mem_mul hv hv) (Submodule.mul_mem_mul hu hw),?_⟩
    change f.lead (2+2) (v*v-u*w) = 0
    rw [map_sub,f.lead_mul hv.2 hv.2,f.lead_mul hu.2 hw.2,eu,ev,ew]
    ring
  obtain ⟨s,hs,eq⟩ := (f.quartic_kernel o ht nt small low).ge hit
  have rel : u*w-v*v+t*s = 0 := by
    change t*s = _ at eq
    rw [eq]
    abel
  have hS : f.lead 2 s ∈ f.leading V 2 := ⟨s,hs,rfl⟩
  have nS : aeval p (f.lead 2 s) ≠ 0 := by
    intro z
    exact f.correction_nonzero o hu hv hw hs ht nt rel b eu ev ew
      ((b.kernel free rank np px py).ge ⟨hS,z⟩)
  obtain ⟨c,hc,lc,prod⟩ := f.derivative_product o hu hv hw hs ht rel (f.fieldAt p)
    (by rw [eu,f.partial_at_mul p b.1 b.1,px,zero_smul,zero_add])
    (by rw [ev,f.partial_at_mul p b.1 b.2.1,px,py,zero_smul,zero_smul,zero_add])
    (by rw [ew,f.partial_at_mul p b.2.1 b.2.1,py,zero_smul,zero_add])
  have nT : f.lead 3 t ≠ 0 := fun h => nt (o.no_fourth ht.1 ((f.lead_eq_zero_iff ht.2).mp h))
  have tl : f.lead 3 t * f.lead 1 c ∈ f.leading V 2 * f.leading V 2 := by
    have read := f.lead_mul (n := 3) (m := 1) (x := t) (y := c) ht.2 hc.2
    rw [show (3+1 : ℕ) = 2+2 from rfl] at read
    exact (f.leading_exact_product V V 2 2).le ⟨t*c,prod,read⟩
  have reading (z : Directions k) : aeval z (f.lead 1 c) = mixedEval p z (f.lead 2 s) := by
    rw [lc,f.partial_mixed p z (f.lead_homogeneous 2 s)]
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  letI := finite_orderSpace (V*V) ρ 4
  letI : FiniteDimensional k (f.leading (V*V) 4) := by unfold leading; infer_instance
  have hi := b.reflection_bound (Q := f.leading (V*V) 4) free rank (f.leading_le V 2) np px py
    hS nS (f.lead_homogeneous 1 c) reading nT tl (f.leading_product V V 2 2)
    (fun _ hr => f.leading_product V V 3 1
      (Submodule.mul_mem_mul ⟨t,ht,rfl⟩ ((f.leading_first o).ge hr)))
  exact (by decide : ¬ 11 ≤ (10:ℕ)) (hi.trans (f.triple_bound o free ht nt))

include o free in
theorem second_rank : finrank k (f.leading V 2) = 5 := by
  rcases f.leading_second_rank o with h|h
  · letI := o.finite
    have e := f.leading_rank V 2
    rw [h,o.dim_second] at e
    change 4 + finrank k (orderSpace V ρ 3) = 5 at e
    have pos : 0 < finrank k (orderSpace V ρ 3) := by omega
    letI : Nontrivial (orderSpace V ρ 3) := Module.nontrivial_of_finrank_pos pos
    obtain ⟨t,nt⟩ := exists_ne (0 : orderSpace V ρ 3)
    have nz : t.val ≠ 0 := fun eq => nt (Subtype.ext eq)
    by_cases hs : 15 ≤ finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R)
    · exact f.rank_five_of_full_square o free hs
    have low := f.rank_loss o t.property nz
    obtain ⟨x,y,b⟩ := binary_of_grid free h (grid_of_small_products (f.leading_le V 2) h (by omega))
    exact (f.binary_exclusion o free h t.property nz (by omega) b).elim
  · exact h

end FanoThreefolds.PanelE.GenusSevenRecognition.Frame

end BinaryExclusion

section Ternary

/-! Coordinates dual to a polar basis, in the original field. -/

open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] [CharZero k]

structure Ternary (k : Type u) [Field k] where
  p : Directions k
  q : Directions k
  r : Directions k
  x : PlaneRing k
  y : PlaneRing k
  z : PlaneRing k
  hx : x ∈ Forms k 1
  hy : y ∈ Forms k 1
  hz : z ∈ Forms k 1
  px : aeval p x = 1
  py : aeval p y = 0
  pz : aeval p z = 0
  qx : aeval q x = 0
  qy : aeval q y = 1
  qz : aeval q z = 0
  rx : aeval r x = 0
  ry : aeval r y = 0
  rz : aeval r z = 1

theorem rank_one_forms (k : Type u) [Field k] : finrank k (Forms k 1) = 3 := by
  rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

theorem eval_basis {d : Fin 3 → Directions k} (hd : LinearIndependent k d)
    (u : Fin 3 → k) :
    ∃ x ∈ Forms k 1, ∀ i, aeval (d i) x = u i := by
  let f : Forms k 1 →ₗ[k] (Fin 3 → k) :=
    LinearMap.pi (fun i => (aeval (d i) : PlaneRing k →ₐ[k] k).toLinearMap.comp (Forms k 1).subtype)
  have span : Submodule.span k (Set.range d) = ⊤ :=
    hd.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_fin_fun,Fintype.card_fin])
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x ex
    have le : Submodule.span k (Set.range d) ≤ LinearMap.ker (evalLine x) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact congrFun ex i
    exact Subtype.ext (eval_zero x.val (fun p => le (span.ge trivial)))
  have onto : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj,rank_one_forms,Module.finrank_fin_fun]
  obtain ⟨x,hx⟩ := onto u
  exact ⟨x.val,x.property,fun i => congrFun hx i⟩

namespace Ternary

variable (t : Ternary k)

theorem evaluations (a b c : k) : ∃ p : Directions k,
    aeval p t.x = a ∧ aeval p t.y = b ∧ aeval p t.z = c := by
  refine ⟨a • t.p + b • t.q + c • t.r,?_,?_,?_⟩
  · simp only [linear_add _ _ t.hx,linear_smul _ _ t.hx,t.px,t.qx,t.rx,mul_one,mul_zero,add_zero]
  · simp only [linear_add _ _ t.hy,linear_smul _ _ t.hy,t.py,t.qy,t.ry,mul_one,mul_zero,add_zero,
      zero_add]
  · simp only [linear_add _ _ t.hz,linear_smul _ _ t.hz,t.pz,t.qz,t.rz,mul_one,mul_zero,zero_add]

theorem nx : t.x ≠ 0 := fun h => one_ne_zero (t.px.symm.trans (by rw [h,map_zero]))
theorem ny : t.y ≠ 0 := fun h => one_ne_zero (t.qy.symm.trans (by rw [h,map_zero]))
theorem nz : t.z ≠ 0 := fun h => one_ne_zero (t.rz.symm.trans (by rw [h,map_zero]))

theorem coordinates (F : PlaneRing k) (hF : F ∈ Forms k 1) :
    ∃ a b c : k, a • t.x + b • t.y + c • t.z = F := by
  let f : Forms k 1 →ₗ[k] (Fin 3 → k) :=
    LinearMap.pi (fun i => (aeval (![t.p,t.q,t.r] i) : PlaneRing k →ₐ[k] k).toLinearMap.comp
      (Forms k 1).subtype)
  have onto : Function.Surjective f := by
    intro a
    refine ⟨⟨a 0 • t.x + a 1 • t.y + a 2 • t.z,Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ t.hx) (Submodule.smul_mem _ _ t.hy))
      (Submodule.smul_mem _ _ t.hz)⟩,?_⟩
    funext i
    change aeval (![t.p,t.q,t.r] i) (a 0 • t.x + a 1 • t.y + a 2 • t.z) = a i
    fin_cases i <;> simp [-MvPolynomial.aeval_eq_eval,t.px,t.py,t.pz,t.qx,t.qy,t.qz,t.rx,t.ry,t.rz]
  have i : Function.Injective f := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun,rank_one_forms] at h
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  refine ⟨aeval t.p F,aeval t.q F,aeval t.r F,?_⟩
  have h : aeval t.p F • t.x + aeval t.q F • t.y + aeval t.r F • t.z ∈ Forms k 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ t.hx)
      (Submodule.smul_mem _ _ t.hy)) (Submodule.smul_mem _ _ t.hz)
  have eq : f ⟨_,h⟩ = f ⟨F,hF⟩ := by
    funext j
    change aeval (![t.p,t.q,t.r] j)
      (aeval t.p F • t.x + aeval t.q F • t.y + aeval t.r F • t.z) =
        aeval (![t.p,t.q,t.r] j) F
    fin_cases j <;> simp [-MvPolynomial.aeval_eq_eval,t.px,t.py,t.pz,t.qx,t.qy,t.qz,t.rx,t.ry,t.rz]
  exact congrArg Subtype.val (i eq)

end Ternary

variable {W : Submodule k (PlaneRing k)}

def NormalPolar (W : Submodule k (PlaneRing k)) (t : Ternary k) : Prop :=
  ∀ F ∈ W, mixedEval t.p t.r F + aeval t.q F = 0

theorem ternary_alternatives [IsAlgClosed k] (le : W ≤ Forms k 2)
    (rank : finrank k W = 5) (free : FreeQuadrics W) :
    ∃ t : Ternary k, Diagonal W t.p t.q ∨ NormalPolar W t := by
  rcases polar_alternatives le rank.le with ⟨p,q,d⟩|⟨_,a,b,c,det,h⟩
  · have lin : LinearIndependent k ![p,q] := linearIndependent_fin2.mpr ⟨d.2.1,by
      intro a ha
      have e : (-1:k) • p + a • q = 0 := by
        change a • q = p at ha
        rw [ha,neg_one_smul,neg_add_cancel]
      exact neg_ne_zero.mpr one_ne_zero (d.cancel le free _ _ e).1⟩
    obtain ⟨r,ind⟩ := exists_linearIndependent_cons_of_lt_finrank lin
      (by rw [Module.finrank_fin_fun]; decide)
    obtain ⟨x,hx,ex⟩ := eval_basis ind ![0,1,0]
    obtain ⟨y,hy,ey⟩ := eval_basis ind ![0,0,1]
    obtain ⟨z,hz,ez⟩ := eval_basis ind ![1,0,0]
    exact ⟨⟨p,q,r,x,y,z,hx,hy,hz,ex 1,ey 1,ez 1,ex 2,ey 2,ez 2,ex 0,ey 0,ez 0⟩,
      Or.inl d⟩
  · have ind : LinearIndependent k ![a,b,c] := Matrix.linearIndependent_rows_of_det_ne_zero det
    obtain ⟨x,hx,ex⟩ := eval_basis ind ![0,1,0]
    obtain ⟨y,hy,ey⟩ := eval_basis ind ![1,0,0]
    obtain ⟨z,hz,ez⟩ := eval_basis ind ![0,0,-2]
    let t : Ternary k := ⟨b,a,(-1/2:k) • c,x,y,z,hx,hy,hz,
      ex 1,ey 1,ez 1,ex 0,ey 0,ez 0,
      by rw [linear_smul _ _ hx,show aeval c x = 0 from ex 2,mul_zero],
      by rw [linear_smul _ _ hy,show aeval c y = 0 from ey 2,mul_zero],
      by rw [linear_smul _ _ hz,show aeval c z = -2 from ez 2]; norm_num⟩
    refine ⟨t,Or.inr ?_⟩
    intro F hF
    change mixedEval b ((-1/2:k) • c) F + aeval a F = 0
    rw [mixed_sym,mixed_smul _ _ _ (le hF),mixed_sym c b,← h F hF,smul_eq_mul]
    ring

end FanoThreefolds.PanelE.GenusSevenRecognition

end Ternary

section TernaryBasis

/-! The two five-dimensional hyperplanes of ternary quadrics. -/

open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] [CharZero k] {W : Submodule k (PlaneRing k)}

theorem sum_five {A : Type*} [AddCommMonoid A] (g : Fin 5 → A) :
    ∑ i, g i = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] <;> rfl

theorem two_form {x y : PlaneRing k} (hx : x ∈ Forms k 1) (hy : y ∈ Forms k 1) :
    x*y ∈ Forms k 2 := (forms_product 1 1).le (Submodule.mul_mem_mul hx hy)

theorem five_kernel (le : W ≤ Forms k 2) (rank : finrank k W = 5)
    (φ : Dual k (PlaneRing k)) (van : ∀ F ∈ W, φ F = 0)
    {q : PlaneRing k} (hq : q ∈ Forms k 2) (nq : φ q ≠ 0) :
    W = Forms k 2 ⊓ LinearMap.ker φ := by
  let H := Forms k 2 ⊓ LinearMap.ker φ
  have strict : H < Forms k 2 := lt_of_le_of_ne inf_le_left (fun e => nq (e.ge hq).2)
  letI := Submodule.finiteDimensional_of_le strict.le
  refine Submodule.eq_of_le_of_finrank_le (fun _ h => ⟨le h,van _ h⟩) ?_
  have d := Submodule.finrank_lt_finrank_of_lt strict
  rw [forms_rank_two] at d
  exact (Nat.le_of_lt_succ d).trans rank.ge

namespace Ternary
variable (t : Ternary k)

noncomputable def flat : Fin 5 → PlaneRing k :=
  ![t.x*t.x,t.y*t.y,t.z*t.z,t.x*t.z,t.y*t.z]

noncomputable def spin : Fin 5 → PlaneRing k :=
  ![t.z*t.z,-(t.y*t.z),t.y*t.y-t.x*t.z,-(t.x*t.y),t.x*t.x]

theorem flat_independent : LinearIndependent k t.flat := by
  rw [Fintype.linearIndependent_iff]
  intro g eq i
  rw [sum_five] at eq
  change g 0 • (t.x*t.x) + (g 1 • (t.y*t.y) + (g 2 • (t.z*t.z) +
    (g 3 • (t.x*t.z) + g 4 • (t.y*t.z)))) = 0 at eq
  have e (a b c : k) : g 0*(a*a) + (g 1*(b*b) + (g 2*(c*c) +
      (g 3*(a*c) + g 4*(b*c)))) = 0 := by
    obtain ⟨v,hx,hy,hz⟩ := t.evaluations a b c
    simpa only [map_add,map_smul,map_mul,map_zero,smul_eq_mul,hx,hy,hz]
      using congrArg (aeval v : PlaneRing k →ₐ[k] k) eq
  have h0 : g 0 = 0 := by simpa using e 1 0 0
  have h1 : g 1 = 0 := by simpa using e 0 1 0
  have h2 : g 2 = 0 := by simpa using e 0 0 1
  have h3 : g 3 = 0 := by simpa [h0,h2] using e 1 0 1
  have h4 : g 4 = 0 := by simpa [h1,h2] using e 0 1 1
  fin_cases i <;> assumption

theorem spin_independent : LinearIndependent k t.spin := by
  rw [Fintype.linearIndependent_iff]
  intro g eq i
  rw [sum_five] at eq
  change g 0 • (t.z*t.z) + (g 1 • (-(t.y*t.z)) + (g 2 • (t.y*t.y-t.x*t.z) +
    (g 3 • (-(t.x*t.y)) + g 4 • (t.x*t.x)))) = 0 at eq
  have e (a b c : k) : g 0*(c*c) + (g 1*(-(b*c)) + (g 2*(b*b-a*c) +
      (g 3*(-(a*b)) + g 4*(a*a)))) = 0 := by
    obtain ⟨v,hx,hy,hz⟩ := t.evaluations a b c
    simpa only [map_add,map_sub,map_neg,map_smul,map_mul,map_zero,smul_eq_mul,hx,hy,hz]
      using congrArg (aeval v : PlaneRing k →ₐ[k] k) eq
  have h0 : g 0 = 0 := by simpa using e 0 0 1
  have h2 : g 2 = 0 := by simpa using e 0 1 0
  have h4 : g 4 = 0 := by simpa using e 1 0 0
  have h1 : g 1 = 0 := by simpa [h0,h2] using e 0 1 1
  have h3 : g 3 = 0 := by simpa [h2,h4] using e 1 1 0
  fin_cases i <;> assumption

theorem flat_kernel (le : W ≤ Forms k 2) (rank : finrank k W = 5)
    (d : Diagonal W t.p t.q) :
    W = Forms k 2 ⊓ LinearMap.ker (mixedEval t.p t.q) := by
  apply five_kernel le rank (mixedEval t.p t.q) d.2.2 (two_form t.hx t.hy)
  rw [mixed_mul _ _ t.hx t.hy,t.px,t.qy,t.py,t.qx]
  norm_num

noncomputable def polar : Dual k (PlaneRing k) :=
  mixedEval t.p t.r + (aeval t.q : PlaneRing k →ₐ[k] k).toLinearMap

theorem polar_apply (F : PlaneRing k) : t.polar F = mixedEval t.p t.r F + aeval t.q F := rfl

theorem spin_kernel (le : W ≤ Forms k 2) (rank : finrank k W = 5)
    (d : NormalPolar W t) : W = Forms k 2 ⊓ LinearMap.ker t.polar := by
  apply five_kernel le rank t.polar d (two_form t.hx t.hz)
  rw [polar_apply,mixed_mul _ _ t.hx t.hz,map_mul,t.px,t.rz,t.pz,t.rx,t.qx,t.qz]
  norm_num

theorem flat_mem (le : W ≤ Forms k 2) (rank : finrank k W = 5)
    (d : Diagonal W t.p t.q) (i : Fin 5) : t.flat i ∈ W := by
  rw [t.flat_kernel le rank d]
  refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
  · fin_cases i
    · exact two_form t.hx t.hx
    · exact two_form t.hy t.hy
    · exact two_form t.hz t.hz
    · exact two_form t.hx t.hz
    · exact two_form t.hy t.hz
  · fin_cases i <;> simp [flat,mixed_mul _ _ t.hx t.hx,mixed_mul _ _ t.hy t.hy,
      mixed_mul _ _ t.hz t.hz,mixed_mul _ _ t.hx t.hz,mixed_mul _ _ t.hy t.hz,
      t.px,t.py,t.pz,t.qx,t.qy,t.qz]

theorem spin_mem (le : W ≤ Forms k 2) (rank : finrank k W = 5)
    (d : NormalPolar W t) (i : Fin 5) : t.spin i ∈ W := by
  rw [t.spin_kernel le rank d]
  refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
  · fin_cases i
    · exact two_form t.hz t.hz
    · exact Submodule.neg_mem _ (two_form t.hy t.hz)
    · exact Submodule.sub_mem _ (two_form t.hy t.hy) (two_form t.hx t.hz)
    · exact Submodule.neg_mem _ (two_form t.hx t.hy)
    · exact two_form t.hx t.hx
  · rw [polar_apply]
    fin_cases i <;> simp [-MvPolynomial.aeval_eq_eval,spin,mixed_mul _ _ t.hx t.hx,mixed_mul _ _ t.hy t.hy,
      mixed_mul _ _ t.hz t.hz,mixed_mul _ _ t.hx t.hz,mixed_mul _ _ t.hy t.hz,
      mixed_mul _ _ t.hx t.hy,t.px,t.py,t.pz,t.qx,t.qy,t.qz,t.rx,t.ry,t.rz]

end Ternary

theorem span_five {A : Type*} [AddCommGroup A] [Module k A]
    {V : Submodule k A} (rank : finrank k V = 5) {v : Fin 5 → A}
    (mem : ∀ i, v i ∈ V) (ind : LinearIndependent k v) :
    Submodule.span k (Set.range v) = V := by
  letI : FiniteDimensional k V := Module.finite_of_finrank_pos (by rw [rank]; decide)
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact mem i)) ?_
  rw [finrank_span_eq_card ind,Fintype.card_fin,rank] <;> decide

end FanoThreefolds.PanelE.GenusSevenRecognition

end TernaryBasis

section TernaryProducts

/-! In the nonsingular case all quartics are products. In the diagonal
case only two extra monomials are needed. -/

open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {W : Submodule k (PlaneRing k)}

theorem rank_four_forms (k : Type u) [Field k] : finrank k (Forms k 4) = 15 := by
  rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

theorem cover_quartics (le : W ≤ Forms k 2) (rank : finrank k W = 5)
    (free : FreeQuadrics W) {g : Fin 5 → PlaneRing k}
    (ind : LinearIndependent k g) (mem : ∀ i, g i ∈ W)
    (φ : Dual k (PlaneRing k)) (ker : W = Forms k 2 ⊓ LinearMap.ker φ)
    {q : PlaneRing k} (hq : q ∈ Forms k 2) (unit : φ q = 1)
    {D : Submodule k (PlaneRing k)} (inc : W*W ≤ D)
    (plus : ∀ i, q*g i ∈ D) : Forms k 4 ≤ D := by
  have gen : Forms k 2 * W = Forms k 4 := by
    change Forms k (1+1) * W = Forms k (1+3)
    rw [← forms_product 1 1,mul_assoc,cubics_full le (by omega) free,forms_product]
  have times : W ≤ D.comap (LinearMap.mulLeft k q) := by
    apply (span_five rank mem ind).ge.trans
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact plus i
  apply gen.ge.trans
  refine Submodule.mul_le.mpr ?_
  intro z hz y hy
  have z' : z - φ z • q ∈ W := by
    rw [ker]
    exact ⟨Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hq),LinearMap.mem_ker.mpr
      (by rw [map_sub,map_smul,unit,smul_eq_mul,mul_one,sub_self])⟩
  have a := inc (Submodule.mul_mem_mul z' hy)
  rw [sub_mul,smul_mul_assoc] at a
  have b : q*y ∈ D := times hy
  exact sub_add_cancel (z*y) (φ z • (q*y)) ▸ D.add_mem a (D.smul_mem _ b)

namespace Ternary
variable (t : Ternary k)
    (le : W ≤ Forms k 2) (rank : finrank k W = 5) (free : FreeQuadrics W)

include le rank free in
theorem spin_products (d : NormalPolar W t) : Forms k 4 ≤ W*W := by
  have m := t.spin_mem le rank d
  have zz : t.z*t.z ∈ W := m 0
  have yz : t.y*t.z ∈ W := (W.neg_mem_iff).mp (m 1)
  have yy : t.y*t.y-t.x*t.z ∈ W := m 2
  have xy : t.x*t.y ∈ W := (W.neg_mem_iff).mp (m 3)
  have xx : t.x*t.x ∈ W := m 4
  refine cover_quartics le rank free t.spin_independent m t.polar (t.spin_kernel le rank d)
    (two_form t.hx t.hz) ?_ le_rfl ?_
  · rw [polar_apply,mixed_mul _ _ t.hx t.hz,map_mul,t.px,t.rz,t.pz,t.rx,t.qx,t.qz]
    norm_num
  intro i
  fin_cases i
  · change t.x*t.z*(t.z*t.z) ∈ W*W
    rw [show t.x*t.z*(t.z*t.z) = t.y*t.z*(t.y*t.z)-t.z*t.z*(t.y*t.y-t.x*t.z) by ring]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul yz yz) (Submodule.mul_mem_mul zz yy)
  · change t.x*t.z*(-(t.y*t.z)) ∈ W*W
    rw [show t.x*t.z*(-(t.y*t.z)) = -(t.z*t.z*(t.x*t.y)) by ring]
    exact Submodule.neg_mem _ (Submodule.mul_mem_mul zz xy)
  · change t.x*t.z*(t.y*t.y-t.x*t.z) ∈ W*W
    rw [show t.x*t.z*(t.y*t.y-t.x*t.z) = t.x*t.y*(t.y*t.z)-t.x*t.x*(t.z*t.z) by ring]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul xy yz) (Submodule.mul_mem_mul xx zz)
  · change t.x*t.z*(-(t.x*t.y)) ∈ W*W
    rw [show t.x*t.z*(-(t.x*t.y)) = -(t.x*t.x*(t.y*t.z)) by ring]
    exact Submodule.neg_mem _ (Submodule.mul_mem_mul xx yz)
  · change t.x*t.z*(t.x*t.x) ∈ W*W
    rw [show t.x*t.z*(t.x*t.x) = t.x*t.y*(t.x*t.y)-t.x*t.x*(t.y*t.y-t.x*t.z) by ring]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul xy xy) (Submodule.mul_mem_mul xx yy)

include le rank free in
theorem flat_products (d : Diagonal W t.p t.q) :
    13 ≤ finrank k (W*W : Submodule k (PlaneRing k)) := by
  let v : Fin 2 → PlaneRing k := ![t.x*t.y*(t.x*t.x),t.x*t.y*(t.y*t.y)]
  let U := Submodule.span k (Set.range v)
  have m := t.flat_mem le rank d
  have xx : t.x*t.x ∈ W := m 0
  have yy : t.y*t.y ∈ W := m 1
  have xz : t.x*t.z ∈ W := m 3
  have yz : t.y*t.z ∈ W := m 4
  have cover : Forms k 4 ≤ W*W ⊔ U := by
    refine cover_quartics le rank free t.flat_independent m (mixedEval t.p t.q)
      (t.flat_kernel le rank d) (two_form t.hx t.hy) ?_ le_sup_left ?_
    · rw [mixed_mul _ _ t.hx t.hy,t.px,t.qy,t.py,t.qx]
      norm_num
    intro i
    fin_cases i
    · exact (show U ≤ W*W ⊔ U from le_sup_right) (Submodule.subset_span ⟨0,rfl⟩)
    · exact (show U ≤ W*W ⊔ U from le_sup_right) (Submodule.subset_span ⟨1,rfl⟩)
    · apply (show W*W ≤ W*W ⊔ U from le_sup_left)
      change t.x*t.y*(t.z*t.z) ∈ W*W
      rw [show t.x*t.y*(t.z*t.z) = t.x*t.z*(t.y*t.z) by ring]
      exact Submodule.mul_mem_mul xz yz
    · apply (show W*W ≤ W*W ⊔ U from le_sup_left)
      change t.x*t.y*(t.x*t.z) ∈ W*W
      rw [show t.x*t.y*(t.x*t.z) = t.x*t.x*(t.y*t.z) by ring]
      exact Submodule.mul_mem_mul xx yz
    · apply (show W*W ≤ W*W ⊔ U from le_sup_left)
      change t.x*t.y*(t.y*t.z) ∈ W*W
      rw [show t.x*t.y*(t.y*t.z) = t.y*t.y*(t.x*t.z) by ring]
      exact Submodule.mul_mem_mul yy xz
  letI := Submodule.finiteDimensional_of_le le
  letI := finite_product (V := W) (U := W)
  letI : Module.Finite k U := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range v))
  have small : finrank k U ≤ 2 := finrank_range_le_card (R := k) v
  have hi := Submodule.finrank_mono cover
  rw [rank_four_forms] at hi
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (W*W) U
  have bound : 15 ≤ finrank k (W*W : Submodule k (PlaneRing k)) + 2 := by
    have upper := sum.le.trans (Nat.add_le_add (le_refl _) small)
    exact hi.trans ((Nat.le_add_right _ _).trans upper)
  exact Nat.le_of_add_le_add_right (show 13 + 2 ≤ _ from bound)

end Ternary
end FanoThreefolds.PanelE.GenusSevenRecognition

end TernaryProducts

section DoubleProducts

/-! The two missing quartics in a diagonal plane are compensated by two
independent product differences with vanishing fourth jet. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Frame

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]
    {ρ : R →ₐ[k] k} {V : Submodule k R}
    (f : Frame ρ) (o : Orders V ρ) (free : FreeQuadrics (f.leading V 2))

theorem lift_family {ι : Type*} {a : ι → PlaneRing k} {n : ℕ}
    (mem : ∀ i, a i ∈ f.leading V n) :
    ∃ z : ι → R, (∀ i, z i ∈ orderSpace V ρ n) ∧ ∀ i, f.lead n (z i) = a i := by
  choose z hz ez using (show ∀ i, ∃ b ∈ orderSpace V ρ n, f.lead n b = a i from mem)
  exact ⟨z,hz,ez⟩

theorem lift_independent {ι : Type*} {a : ι → PlaneRing k} {z : ι → R} {n : ℕ}
    (eq : ∀ i, f.lead n (z i) = a i) (lin : LinearIndependent k a) :
    LinearIndependent k z := by
  apply LinearIndependent.of_comp (f.lead n)
  rwa [show f.lead n ∘ z = a from funext eq]

private theorem factor_diagonal {X Y Z A B : R} {a b r s : k}
    (e : a • (X*Z-A*A) + b • (Y*Z-B*B) = 0)
    (hr : r^2 = a) (hs : s^2 = -b) :
    Z * (a • X + b • Y) = (r • A + s • B) * (r • A + (-s) • B) := by
  have er := congrArg (algebraMap k R) hr
  have es := congrArg (algebraMap k R) hs
  rw [map_pow] at er
  rw [map_pow,map_neg] at es
  simp only [Algebra.smul_def,map_neg] at e ⊢
  linear_combination e - A^2 * er + B^2 * es

include o in
private theorem flat_differences (t : Ternary k)
    {z : Fin 5 → R} (mem : ∀ i, z i ∈ orderSpace V ρ 2)
    (eq : ∀ i, f.lead 2 (z i) = t.flat i) :
    LinearIndependent k ![z 0*z 2-z 3*z 3,z 1*z 2-z 4*z 4] := by
  rw [Fintype.linearIndependent_iff]
  intro g e i
  rw [Fin.sum_univ_two] at e
  change g 0 • (z 0*z 2-z 3*z 3) + g 1 • (z 1*z 2-z 4*z 4) = 0 at e
  have lead2 : f.lead 2 (z 2) = t.z*t.z := eq 2
  have lead3 : f.lead 2 (z 3) = t.x*t.z := eq 3
  have lead4 : f.lead 2 (z 4) = t.y*t.z := eq 4
  have ne : z 2 ≠ 0 := fun h =>
    mul_ne_zero t.nz t.nz (lead2.symm.trans (by rw [h,map_zero]))
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (g 0) zero_lt_two
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-g 1) zero_lt_two
  have van (c : k) (hc : c^2 = -g 1)
      (hit : r • z 3 + c • z 4 ∈ Submodule.span k {z 2}) : g i = 0 := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hit
    have h := congrArg (f.lead 2) ha
    rw [map_smul,map_add,map_smul,map_smul,lead2,lead3,lead4,← smul_mul_assoc,
      ← smul_mul_assoc,← smul_mul_assoc,← add_mul] at h
    have l := mul_right_cancel₀ t.nz h
    have nr : r = 0 := by
      simpa only [map_add,map_smul,t.pz,t.px,t.py,smul_zero,add_zero,smul_eq_mul,mul_one,mul_zero]
        using (congrArg (aeval t.p : PlaneRing k →ₐ[k] k) l).symm
    have nc : c = 0 := by
      simpa only [map_add,map_smul,t.qz,t.qx,t.qy,smul_zero,zero_add,smul_eq_mul,mul_one,mul_zero]
        using (congrArg (aeval t.q : PlaneRing k →ₐ[k] k) l).symm
    fin_cases i
    · simpa [nr] using hr.symm
    · simpa [nc] using hc.symm
  by_cases h : r • z 3 + s • z 4 ∈ Submodule.span k {z 2}
  · exact van s hs h
  exact van (-s) (by rw [neg_sq,hs]) (o.primitive.line (mem 2).1
    (V.add_mem (V.smul_mem _ (mem 3).1) (V.smul_mem _ (mem 4).1)) ne h
    (V.add_mem (V.smul_mem _ (mem 0).1) (V.smul_mem _ (mem 1).1))
    (V.add_mem (V.smul_mem _ (mem 3).1) (V.smul_mem _ (mem 4).1)) (factor_diagonal e hr hs))

include o in
private theorem flat_kernel_rank (t : Ternary k)
    (mem : ∀ i, t.flat i ∈ f.leading V 2) :
    2 ≤ finrank k ((orderSpace V ρ 2 * orderSpace V ρ 2) ⊓
      LinearMap.ker (f.lead (2+2)) : Submodule k R) := by
  obtain ⟨z,hz,eq⟩ := f.lift_family mem
  let U := orderSpace V ρ 2
  let K := U*U ⊓ LinearMap.ker (f.lead (2+2))
  letI := o.finite
  letI : FiniteDimensional k U := finite_orderSpace V ρ 2
  letI := finite_product (V := U) (U := U)
  letI : FiniteDimensional k K := Submodule.finiteDimensional_of_le
    (show K ≤ U*U from inf_le_left)
  let v : Fin 2 → R := ![z 0*z 2-z 3*z 3,z 1*z 2-z 4*z 4]
  have hit (i j : Fin 5) (e : t.flat i * t.flat 2 = t.flat j * t.flat j) :
      z i*z 2-z j*z j ∈ K := by
    refine ⟨(U*U).sub_mem (Submodule.mul_mem_mul (hz _) (hz _))
      (Submodule.mul_mem_mul (hz _) (hz _)),LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub,f.lead_mul (hz i).2 (hz 2).2,f.lead_mul (hz j).2 (hz j).2,
      eq,eq,eq,e,sub_self]
  have le : Submodule.span k (Set.range v) ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hit 0 3 (by change t.x*t.x*(t.z*t.z) = t.x*t.z*(t.x*t.z); ring)
    · exact hit 1 4 (by change t.y*t.y*(t.z*t.z) = t.y*t.z*(t.y*t.z); ring)
  have bound := Submodule.finrank_mono le
  have ind : LinearIndependent k v := f.flat_differences o t hz eq
  rw [finrank_span_eq_card ind,Fintype.card_fin] at bound
  exact bound

include o free in
theorem double_products :
    15 ≤ finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R) := by
  let U := orderSpace V ρ 2
  let W := f.leading V 2
  letI := o.finite
  letI : FiniteDimensional k U := finite_orderSpace V ρ 2
  letI := finite_product (V := U) (U := U)
  have le : W ≤ Forms k 2 := f.leading_le V 2
  letI := Submodule.finiteDimensional_of_le le
  letI := finite_product (V := W) (U := W)
  have rank := f.second_rank o free
  have e := rank_split (U*U) (f.lead (2+2))
  rw [show (U*U).map (f.lead (2+2)) = W*W from f.leading_exact_product V V 2 2] at e
  obtain ⟨t,d|d⟩ := ternary_alternatives le rank free
  · have h := t.flat_products le rank free d
    have e₂ : 2 ≤ finrank k (U*U ⊓ LinearMap.ker (f.lead (2+2)) : Submodule k R) :=
      f.flat_kernel_rank o t (t.flat_mem le rank d)
    exact (Nat.add_le_add h e₂).trans e.le
  · have h := Submodule.finrank_mono (t.spin_products le rank free d)
    rw [rank_four_forms] at h
    exact h.trans ((Nat.le_add_right _ _).trans e.le)

end FanoThreefolds.PanelE.GenusSevenRecognition.Frame

end DoubleProducts
