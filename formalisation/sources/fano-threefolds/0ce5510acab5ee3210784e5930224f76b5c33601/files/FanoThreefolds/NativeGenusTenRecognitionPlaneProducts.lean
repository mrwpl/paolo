import FanoThreefolds.NativeGenusTenRecognitionSpace

/-! Products of a space of vector-valued polynomials by all three plane
variables. We use two evaluations and restriction to the line they span. -/

open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition.Plane
open GenusBound.Products

variable {k : Type u} [Field k] {ι : Type}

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

private theorem through (p q : Fin 3 → k) :
    ∃ b ∈ PlaneForms k 1, b ≠ 0 ∧ aeval p b = 0 ∧ aeval q b = 0 := by
  let U := PlaneForms k 1
  letI : Module.Finite k U := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) k 1)
  let f := ((aeval p).toLinearMap.prod (aeval q).toLinearMap).comp U.subtype
  have dim : finrank k U = 3 := by
    rw [show U = homogeneousSubmodule (Fin 3) k 1 from rfl,finrank_homogeneousSubmodule,
      Fintype.card_fin]
    decide
  obtain ⟨a,na,ha⟩ := nonzero_kernel f (by rw [dim,finrank_prod,finrank_self]; decide)
  exact ⟨a.val,a.property,fun e => na (Subtype.ext e),congrArg Prod.fst ha,congrArg Prod.snd ha⟩

private noncomputable def onLine (p q : Fin 3 → k) : PlaneRing k →ₐ[k] PlaneRing k :=
  aeval (fun i => C (p i) + MvPolynomial.X (0 : Fin 3) * C (q i))

private theorem onLine_value (p q : Fin 3 → k) (b : PlaneRing k) :
    aeval (0 : Fin 3 → k) (onLine p q b) = aeval p b := by
  have eq : (aeval (0 : Fin 3 → k)).comp (onLine p q) = aeval p := by
    ext i
    simp [onLine,aeval_X]
  exact DFunLike.congr_fun eq b

private theorem onLine_linear (p q : Fin 3 → k) {b : PlaneRing k} (hb : b ∈ PlaneForms k 1) :
    onLine p q b = C (aeval p b) + MvPolynomial.X 0 * C (aeval q b) := by
  rw [PlaneForms, homogeneousSubmodule_one_eq_span_X] at hb
  refine Submodule.span_induction (p := fun z _ =>
    onLine p q z = C (aeval p z) + MvPolynomial.X 0 * C (aeval q z)) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨i,rfl⟩
    simp only [onLine,aeval_X]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add,hx,hy]
    ring
  · intro a x _ hx
    rw [map_smul,map_smul (aeval p),map_smul (aeval q),hx,MvPolynomial.smul_eq_C_mul]
    simp only [smul_eq_mul,map_mul]
    ring

private noncomputable def sample (p : Fin 3 → k) (i : ι) :
    (ι → PlaneRing k) →ₗ[k] k := (aeval p).toLinearMap.comp (LinearMap.proj i)

private theorem good_value [Infinite k] (u : ι → PlaneRing k) (hu : u ≠ 0)
    (a : PlaneRing k) (na : a ≠ 0) :
    ∃ (p : Fin 3 → k) (i : ι), aeval p a ≠ 0 ∧ sample p i u ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! bad
    exact hu (funext bad)
  by_contra! bad
  apply mul_ne_zero na hi
  apply MvPolynomial.funext
  intro p
  change aeval p (a * u i) = aeval p 0
  rw [map_mul,map_zero]
  by_cases h : aeval p a = 0
  · rw [h,zero_mul]
  · exact mul_eq_zero_of_right _ (bad p i h)

private noncomputable def leftProduct (a : PlaneRing k) (U : Submodule k (ι → PlaneRing k)) :
    U →ₗ[k] (ι → PlaneRing k) where
  toFun v := a • v.val
  map_add' v w := smul_add a v.val w.val
  map_smul' c v := smul_comm a c v.val

private theorem leftProduct_inj {a : PlaneRing k} (na : a ≠ 0)
    (U : Submodule k (ι → PlaneRing k)) : Function.Injective (leftProduct a U) := by
  intro v w h
  exact Subtype.ext (funext fun i => mul_left_cancel₀ na (congrFun h i))

private theorem sample_smul (p : Fin 3 → k) (i : ι) (b : PlaneRing k) (v : ι → PlaneRing k) :
    sample p i (b • v) = aeval p b * sample p i v := map_mul (aeval p) b (v i)

private theorem line_cancel {a b : PlaneRing k} {p q : Fin 3 → k}
    (ha : a ∈ PlaneForms k 1) (hb : b ∈ PlaneForms k 1)
    (ap : aeval p a = 0) (aq : aeval q a ≠ 0)
    (bp : aeval p b = 0) (bq : aeval q b = 0)
    (u v : PlaneRing k) (eq : a * u = b * v) : aeval p u = 0 := by
  have naz : onLine p q a ≠ 0 := by
    rw [onLine_linear p q ha,ap,map_zero,zero_add]
    exact mul_ne_zero (X_ne_zero _) (C_ne_zero.mpr aq)
  have bz : onLine p q b = 0 := by
    rw [onLine_linear p q hb,bp,bq,map_zero,mul_zero,add_zero]
  have h := congrArg (onLine p q) eq
  rw [map_mul,map_mul,bz,zero_mul] at h
  rw [← onLine_value p q u,(mul_eq_zero.mp h).resolve_left naz,map_zero]

private theorem all_products (S D : Submodule k (ι → PlaneRing k))
    (inc : ∀ i : Fin 3, ∀ x ∈ S, (MvPolynomial.X i : PlaneRing k) • x ∈ D)
    {b : PlaneRing k} (hb : b ∈ PlaneForms k 1) {x} (hx : x ∈ S) : b • x ∈ D := by
  rw [PlaneForms, homogeneousSubmodule_one_eq_span_X] at hb
  refine Submodule.span_induction (p := fun z _ => z • x ∈ D) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨i,rfl⟩
    exact inc i x hx
  · rw [zero_smul]
    exact D.zero_mem
  · intro y z _ _ hy hz
    rw [add_smul]
    exact D.add_mem hy hz
  · intro c y _ hy
    rw [smul_assoc]
    exact D.smul_mem c hy

set_option maxHeartbeats 520000 in
/-- Three independent new dimensions arise beyond multiplication by a
single linear form through two suitably chosen points. -/
theorem products_rank [Infinite k] (S D : Submodule k (ι → PlaneRing k))
    [Module.Finite k S] [Module.Finite k D] (two : 2 ≤ finrank k S)
    (inc : ∀ i : Fin 3, ∀ x ∈ S, (MvPolynomial.X i : PlaneRing k) • x ∈ D) :
    finrank k S + 3 ≤ finrank k D := by
  letI := Module.nontrivial_of_finrank_pos (show 0 < finrank k S by omega)
  obtain ⟨v,nv⟩ := exists_ne (0 : S)
  let c : PlaneRing k := MvPolynomial.X 0
  obtain ⟨p,i,cp,vp⟩ := good_value v.val (fun e => nv (Subtype.ext e)) c (X_ne_zero _)
  obtain ⟨a,ha,na,ap,_⟩ := through p p
  obtain ⟨w,nw,wp⟩ := nonzero_kernel ((sample p i).comp S.subtype)
    (by rw [finrank_self]; omega)
  change sample p i w.val = 0 at wp
  obtain ⟨q,j,aq,wq⟩ := good_value w.val (fun e => nw (Subtype.ext e)) a na
  obtain ⟨b,hb,nb,bp,bq⟩ := through p q
  let F := D ⊓ LinearMap.ker (sample p i)
  let G := F ⊓ LinearMap.ker (sample q j)
  letI : Module.Finite k F := Module.Finite.of_injective
    (Submodule.inclusion (show F ≤ D from inf_le_left)) (Submodule.inclusion_injective _)
  letI : Module.Finite k G := Module.Finite.of_injective
    (Submodule.inclusion (show G ≤ F from inf_le_left)) (Submodule.inclusion_injective _)
  have fd : F < D := by
    apply lt_of_le_not_ge inf_le_left
    intro h
    have e := (h (inc 0 v.val v.property)).2
    exact mul_ne_zero cp vp ((sample_smul p i c v.val).symm.trans (LinearMap.mem_ker.mp e))
  have into {z} (hz : z ∈ S) : a • z ∈ F := by
    refine ⟨all_products S D inc ha hz,LinearMap.mem_ker.mpr ?_⟩
    rw [sample_smul,ap,zero_mul]
  have gf : G < F := by
    apply lt_of_le_not_ge inf_le_left
    intro h
    have e := (h (into w.property)).2
    exact mul_ne_zero aq wq ((sample_smul q j a w.val).symm.trans (LinearMap.mem_ker.mp e))
  have bg : LinearMap.range (leftProduct b S) < G := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨x,rfl⟩
      change b • x.val ∈ G
      refine ⟨⟨all_products S D inc hb x.property,LinearMap.mem_ker.mpr ?_⟩,
        LinearMap.mem_ker.mpr ?_⟩
      · rw [sample_smul,bp,zero_mul]
      rw [sample_smul,bq,zero_mul]
    intro le
    let d := sample q j v.val / sample q j w.val
    let z := v.val - d • w.val
    have zm : z ∈ S := S.sub_mem v.property (S.smul_mem d w.property)
    have zq : sample q j z = 0 := by
      dsimp only [z,d]
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ wq,sub_self]
    have zp : sample p i z ≠ 0 := by
      simpa only [z,map_sub,map_smul,wp,smul_zero, sub_zero] using vp
    have ag : a • z ∈ G := ⟨into zm,LinearMap.mem_ker.mpr (by rw [sample_smul,zq,mul_zero])⟩
    obtain ⟨y,hy⟩ := le ag
    exact zp (line_cancel ha hb ap aq bp bq (z i) (y.val i) (congrFun hy.symm i))
  have h₁ := Submodule.finrank_lt_finrank_of_lt fd
  have h₂ := Submodule.finrank_lt_finrank_of_lt gf
  have h₃ := Submodule.finrank_lt_finrank_of_lt bg
  rw [LinearMap.finrank_range_of_inj (leftProduct_inj nb S)] at h₃
  omega


private theorem extend_products (d : Fin 3 → ι → PlaneRing k)
    (D : Submodule k (ι → PlaneRing k))
    (h : ∀ i j : Fin 3, (MvPolynomial.X i : PlaneRing k) • d j ∈ D) (i : Fin 3) :
    ∀ x ∈ Submodule.span k (Set.range d), (MvPolynomial.X i : PlaneRing k) • x ∈ D := by
  intro x hx
  refine Submodule.span_induction
    (p := fun z _ => (MvPolynomial.X i : PlaneRing k) • z ∈ D) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j,rfl⟩
    exact h i j
  · rw [smul_zero]
    exact D.zero_mem
  · intro a b _ _ ha hb
    rw [smul_add]
    exact D.add_mem ha hb
  · intro c y _ hy
    rw [smul_comm (MvPolynomial.X i : PlaneRing k) c]
    exact D.smul_mem c hy

private theorem recover_diagonal (d : Fin 3 → ι → PlaneRing k)
    (D : Submodule k (ι → PlaneRing k)) (z : ι → PlaneRing k)
    (h : ∀ i j : Fin 3, (MvPolynomial.X i : PlaneRing k) • d j -
          (if j = i then z else 0) ∈ D) (dep : ¬ LinearIndependent k d) : z ∈ D := by
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨a,rel,i,nz⟩ := dep
  have sum := D.sum_mem (t := Finset.univ) (f := fun j =>
      a j • ((MvPolynomial.X i : PlaneRing k) • d j - (if j = i then z else 0)))
    (fun j _ => D.smul_mem (a j) (h i j))
  have comm (j : Fin 3) : a j • ((MvPolynomial.X i : PlaneRing k) • d j) =
      (MvPolynomial.X i : PlaneRing k) • a j • d j := smul_comm _ _ _
  simp only [smul_sub,comm,Finset.sum_sub_distrib,← Finset.smul_sum,rel,smul_zero,
    smul_ite_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,zero_sub] at sum
  exact (D.smul_mem_iff nz).mp ((D.neg_mem_iff).mp sum)

set_option maxHeartbeats 360000 in
/-- If the trace-free products of the three coordinates with three vectors
have dimension at most four, those vectors have a common direction. -/
theorem trace_direction [Infinite k] (d : Fin 3 → ι → PlaneRing k)
    (D : Submodule k (ι → PlaneRing k)) [Module.Finite k D] (z : ι → PlaneRing k)
    (dim : finrank k D ≤ 4)
    (h : ∀ i j : Fin 3, (MvPolynomial.X i : PlaneRing k) • d j -
          (if j = i then z else 0) ∈ D) :
    ∃ (j : Fin 3) (v : Fin 3 → k), v j = 1 ∧ ∀ i, d i = v i • d j := by
  classical
  let S := Submodule.span k (Set.range d)
  letI : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range d)
  have inc (E : Submodule k (ι → PlaneRing k)) (le : D ≤ E) (mem : z ∈ E) :
      ∀ i : Fin 3, ∀ x ∈ S, (MvPolynomial.X i : PlaneRing k) • x ∈ E := by
    apply extend_products
    intro i j
    have hh : (if j = i then z else 0) ∈ E := by split <;> first | exact mem | exact E.zero_mem
    exact (E.sub_mem_iff_left hh).mp (le (h i j))
  have dep : ¬ LinearIndependent k d := by
    intro ind
    have rank : finrank k S = 3 := (finrank_span_eq_card ind).trans (Fintype.card_fin _)
    let T := Submodule.span k {z}
    have high : finrank k T ≤ 1 := (finrank_span_le_card ({z} : Set (ι → PlaneRing k))).trans (by simp)
    have ez : z ∈ D ⊔ T := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z))
    have up := Submodule.finrank_add_le_finrank_add_finrank D T
    have low := products_rank S (D ⊔ T) (by omega) (inc _ le_sup_left ez)
    omega
  have bound : finrank k S ≤ 1 := by
    by_contra! bad
    have low := products_rank S D bad (inc _ le_rfl (recover_diagonal d D z h dep))
    omega
  by_cases zero : ∀ i, d i = 0
  · exact ⟨0,fun _ => 1,rfl,fun i => by simp only [one_smul,zero]⟩
  push Not at zero
  obtain ⟨j,hj⟩ := zero
  have eq : Submodule.span k {d j} = S := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem (d j) S).mpr (Submodule.subset_span ⟨j,rfl⟩))
    (bound.trans (finrank_span_singleton hj).ge)
  have each (i) : ∃ a : k, a • d j = d i := by
    apply Submodule.mem_span_singleton.mp
    rw [eq]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose v hv using each
  refine ⟨j,v,?_,fun i => (hv i).symm⟩
  have zz : (v j - 1) • d j = 0 := by rw [sub_smul,hv j,one_smul,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp zz).resolve_right hj)

end FanoThreefolds.PanelE.GenusTenRecognition.Plane
