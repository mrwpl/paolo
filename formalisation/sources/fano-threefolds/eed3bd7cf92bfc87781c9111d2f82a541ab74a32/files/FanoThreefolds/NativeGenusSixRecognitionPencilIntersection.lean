import FanoThreefolds.NativeGenusSixRecognitionPencilSupport

/-! Free systems of four ternary quadrics cannot contain three independent
multiples of one line. Two distinct pencils with fixed linear factors
therefore meet in the product of those factors. -/

open Module MvPolynomial
open scoped Pointwise

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition.Ternary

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

variable {W P Q : Submodule k (PlaneRing k)} {l m : PlaneRing k}

theorem span_le_two {U : Submodule k (PlaneRing k)}
    {x y : PlaneRing k} (hx : x ∈ U) (hy : y ∈ U) : Submodule.span k {x,y} ≤ U := by
  intro p hp
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hp
  exact U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy)

private theorem pair_exhausts {U : Submodule k (PlaneRing k)}
    {x y : PlaneRing k} (hx : x ∈ P) (hy : y ∈ P) (nx : x ≠ 0)
    (out : y ∉ Submodule.span k {x}) (dim : finrank k P = 2) (ux : x ∈ U) (uy : y ∈ U) :
    P ≤ U := by
  letI : FiniteDimensional k P := Module.finite_of_finrank_pos (by rw [dim]; decide)
  have eq := Submodule.eq_of_le_of_finrank_le (span_le_two hy hx)
    (show finrank k P ≤ finrank k (Submodule.span k {y,x}) by rw [dim,span_pair_rank nx out])
  exact eq.ge.trans (span_le_two uy ux)

variable [IsAlgClosed k]

private theorem no_three_multiples (incl : W ≤ Forms k 2) (dim : finrank k W = 4)
    (free : FreeQuadrics W) (sub : P ≤ W) (low : 3 ≤ finrank k P)
    (hl : l ∈ Forms k 1) (nl : l ≠ 0) (div : ∀ F ∈ P, l ∣ F) : False := by
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [dim]; decide)
  letI : FiniteDimensional k P := Module.finite_of_finrank_pos (by omega)
  have factor (f) (hf : f ∈ P) : ∃ t ∈ Forms k 1, f = l*t :=
    divide_quadric hl (incl (sub hf)) nl (div f hf)
  have bound : P ≤ (Forms k 1).map (LinearMap.mulLeft k l) := by
    intro f hf
    obtain ⟨t,ht,eq⟩ := factor f hf
    exact ⟨t,ht,eq.symm⟩
  have high := (Submodule.finrank_mono bound).trans
    ((Submodule.finrank_map_le _ _).trans (line_dim k).le)
  obtain ⟨d,hd,out⟩ := outside W P (by omega)
  have sup : P ⊔ Submodule.span k {d} = W := by
    have lt : P < P ⊔ Submodule.span k {d} :=
      lt_of_le_not_ge le_sup_left (fun le => out (le (show d ∈ P ⊔ Submodule.span k {d}
        from (show Submodule.span k {d} ≤ P ⊔ Submodule.span k {d} from le_sup_right)
          (Submodule.subset_span (by simp)))))
    have rank := Submodule.finrank_lt_finrank_of_lt lt
    exact Submodule.eq_of_le_of_finrank_le
      (sup_le sub ((Submodule.span_singleton_le_iff_mem d W).mpr hd)) (by omega)
  let D := (Forms k 2).map (LinearMap.mulLeft k l)
  let E := (Forms k 1).map (LinearMap.mulLeft k d)
  have inc : Forms k 1 * W ≤ D ⊔ E := by
    apply Submodule.mul_le.mpr
    intro x hx f hf
    obtain ⟨g,hg,y,hy,rfl⟩ := Submodule.mem_sup.mp (sup.ge hf)
    obtain ⟨t,ht,rfl⟩ := factor g hg
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [mul_add,mul_smul_comm]
    apply Submodule.mem_sup.mpr
    refine ⟨x * (l*t),⟨x*t,forms_mul hx ht,?_⟩,c • (x*d),?_,rfl⟩
    · change l * (x*t) = _
      ring
    · exact E.smul_mem c (show x*d ∈ E from ⟨x,hx,mul_comm d x⟩)
  rw [cubics_full incl dim.ge free] at inc
  have total := Submodule.finrank_mono inc
  rw [forms_rank_three] at total
  have hiD : finrank k D ≤ 6 := (Submodule.finrank_map_le _ _).trans (forms_rank_two k).le
  have hiE : finrank k E ≤ 3 := (Submodule.finrank_map_le _ _).trans (line_dim k).le
  have sum := Submodule.finrank_add_le_finrank_add_finrank D E
  exact (by decide : ¬ (10 : ℕ) ≤ 6 + 3)
    (total.trans (sum.trans (Nat.add_le_add hiD hiE)))

/-- A chain of three independent quadratic products. -/
structure Chain (W : Submodule k (PlaneRing k)) (l m a b : PlaneRing k) : Prop where
  left : l ∈ Forms k 1
  right : m ∈ Forms k 1
  first : a ∈ Forms k 1
  last : b ∈ Forms k 1
  nz : l ≠ 0
  outside : m ∉ Submodule.span k {l}
  entries : ∀ i, ![l*a,l*m,m*b] i ∈ W
  independent : LinearIndependent k ![l*a,l*m,m*b]

set_option maxHeartbeats 600000 in
theorem chain_of_pencils (incl : W ≤ Forms k 2) (dim : finrank k W = 4)
    (free : FreeQuadrics W) (p : Pencil W P l) (q : Pencil W Q m) (diff : ¬ Q ≤ P) :
    ∃ a b, Chain W l m a b := by
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [dim]; decide)
  letI : FiniteDimensional k P := Module.finite_of_finrank_pos (by rw [p.dim]; decide)
  letI : FiniteDimensional k Q := Module.finite_of_finrank_pos (by rw [q.dim]; decide)
  have sub : P ⊔ Q ≤ W := sup_le p.sub q.sub
  have lt : P < P ⊔ Q := lt_of_le_not_ge le_sup_left
    (fun le => diff (le_sup_right.trans le))
  have low : 3 ≤ finrank k ↥(P ⊔ Q) := by
    have d := Submodule.finrank_lt_finrank_of_lt lt
    rw [p.dim] at d
    exact d
  have cop : ¬ l ∣ m := by
    intro dvd
    refine no_three_multiples incl dim free sub low p.lin p.nz ?_
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    exact dvd_add (p.divides x hx) (dvd.trans (q.divides y hy))
  have out : m ∉ Submodule.span k {l} := by
    intro e
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp e
    apply cop
    exact ⟨C c,by rw [← hc,MvPolynomial.smul_eq_C_mul,mul_comm]⟩
  have proper : P ⊔ Q < W := by
    refine lt_of_le_of_ne sub ?_
    intro eq
    obtain ⟨z,nz,hz,hz'⟩ := meet_lines p.lin q.lin
    apply nz
    apply free
    intro f hf
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (eq.ge hf)
    obtain ⟨u,rfl⟩ := p.divides x hx
    obtain ⟨v,rfl⟩ := q.divides y hy
    rw [map_add,map_mul,map_mul,hz,hz',zero_mul,zero_mul,zero_add]
  have sum := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have d := Submodule.finrank_lt_finrank_of_lt proper
  rw [p.dim,q.dim] at sum
  rw [dim] at d
  have pos : 0 < finrank k ↥(P ⊓ Q) := by omega
  letI := Module.nontrivial_of_finrank_pos pos
  obtain ⟨w,nw⟩ := exists_ne (0 : ↥(P ⊓ Q))
  have ne : w.val ≠ 0 := fun h => nw (Subtype.ext h)
  have dv : l*m ∣ w.val := by
    obtain ⟨r,er⟩ := q.divides w.val w.property.2
    have lr : l ∣ r := ((prime_line l p.lin p.nz).dvd_or_dvd
      (show l ∣ m*r from er ▸ p.divides w.val w.property.1)).resolve_left cop
    obtain ⟨b,hb⟩ := lr
    exact ⟨b,by rw [er,hb]; ring⟩
  have nlm := mul_ne_zero p.nz q.nz
  have scalar := scalar_of_dvd (forms_mul p.lin q.lin) (incl (p.sub w.property.1)) nlm dv
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp scalar
  have nc : c ≠ 0 := fun z => ne (by rw [← hc,z,zero_smul])
  have both : l*m ∈ (P ⊓ Q : Submodule k (PlaneRing k)) := by
    have h := (P ⊓ Q : Submodule k (PlaneRing k)).smul_mem c⁻¹ w.property
    rwa [← hc,inv_smul_smul₀ nc] at h
  obtain ⟨x,hx,ox⟩ := outside P (Submodule.span k {l*m})
    (by rw [p.dim,finrank_span_singleton nlm]; decide)
  obtain ⟨y,hy,oy⟩ := outside Q (Submodule.span k {l*m})
    (by rw [q.dim,finrank_span_singleton nlm]; decide)
  obtain ⟨a,ha,rfl⟩ := divide_quadric p.lin (incl (p.sub hx)) p.nz (p.divides x hx)
  obtain ⟨b,hb,rfl⟩ := divide_quadric q.lin (incl (q.sub hy)) q.nz (q.divides y hy)
  refine ⟨a,b,p.lin,q.lin,ha,hb,p.nz,out,?_,?_⟩
  · intro i
    fin_cases i
    · exact p.sub hx
    · exact p.sub both.1
    · exact q.sub hy
  · let U := supportSpace ![l*a,l*m,m*b]
    have : FiniteDimensional k U :=
      FiniteDimensional.span_of_finite k (Set.finite_range (![l*a,l*m,m*b] : Ternary k))
    have w0 : l*a ∈ U := Submodule.subset_span ⟨0,rfl⟩
    have w1 : l*m ∈ U := Submodule.subset_span ⟨1,rfl⟩
    have w2 : m*b ∈ U := Submodule.subset_span ⟨2,rfl⟩
    have inc : P ⊔ Q ≤ U := sup_le
      (pair_exhausts both.1 hx nlm ox p.dim w1 w0)
      (pair_exhausts both.2 hy nlm oy q.dim w1 w2)
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change Fintype.card (Fin 3) ≤ finrank k U
    rw [Fintype.card_fin]
    exact low.trans (Submodule.finrank_mono inc)

/-- If neither of two independent syzygies has three independent entries,
the two different supports give a chain of three products. -/
theorem rows_or_chain [CharZero k] (incl : W ≤ Forms k 2) (dim : finrank k W = 4)
    (free : FreeQuadrics W) :
    (∃ A B, MinorRows W A B) ∨ ∃ l m a b, Chain W l m a b := by
  obtain ⟨s,t,hs,ht,ns,nt⟩ := two_relations incl dim
  by_cases si : LinearIndependent k s
  · exact Or.inl (rows_of_independent incl hs si)
  by_cases ti : LinearIndependent k t
  · exact Or.inl (rows_of_independent incl ht ti)
  have nz : t ≠ 0 := fun e => nt (by rw [e]; exact Submodule.zero_mem _)
  obtain ⟨⟨l,p⟩,uniq⟩ := pencil_of_dependent incl hs ns si
  obtain ⟨⟨m,q⟩,_⟩ := pencil_of_dependent incl ht nz ti
  obtain ⟨a,b,C⟩ := chain_of_pencils incl dim free p q (fun le => nt (uniq t ht le))
  exact Or.inr ⟨l,m,a,b,C⟩

end FanoThreefolds.PanelE.GenusSixRecognition.Ternary
