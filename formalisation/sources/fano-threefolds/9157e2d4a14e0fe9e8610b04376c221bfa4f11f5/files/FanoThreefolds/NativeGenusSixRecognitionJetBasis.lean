import FanoThreefolds.NativeGenusSixRecognitionChartJets

open Module MvPolynomial
open scoped Pointwise

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {V : Submodule k R} {ρ : R →ₐ[k] k}

/-- Affine parameters with the standard linear jets, together with a
basis of double-point sections. The section defining the pivot reads as one. -/
structure JetBasis (V : Submodule k R) {ρ : R →ₐ[k] k} (f : Frame ρ)
    (x : Fin 3 → R) (y : Fin 4 → R) : Prop where
  orders : ChartOrders V ρ
  free : FreeQuadrics (f.leading V 2)
  parameters : ∀ i, x i ∈ orderSpace V ρ 1
  axes : ∀ i, f.lead 1 (x i) = MvPolynomial.X i
  doubles : ∀ i, y i ∈ orderSpace V ρ 2
  independent : LinearIndependent k y
  span : Submodule.span k (Set.range y) = orderSpace V ρ 2

variable [CharZero k]

/-- Every prescribed basis of the four-dimensional space of leading
quadrics can be lifted while keeping the first jets fixed. -/
theorem ChartOrders.lift_basis (o : ChartOrders V ρ) (f : Frame ρ)
    (free : FreeQuadrics (f.leading V 2))
    (l : Fin 4 → PlaneRing k) (mem : ∀ i, l i ∈ f.leading V 2)
    (ind : LinearIndependent k l) :
    ∃ (x : Fin 3 → R) (y : Fin 4 → R), JetBasis V f x y ∧
      ∀ i, f.lead 2 (y i) = l i := by
  have axes (i : Fin 3) : ∃ t ∈ orderSpace V ρ 1, f.lead 1 t = MvPolynomial.X i :=
    (o.leading_first f).ge (isHomogeneous_X k i)
  choose x hx leadX using axes
  choose y hy leadY using
    (show ∀ i, ∃ t ∈ orderSpace V ρ 2, f.lead 2 t = l i from mem)
  have lin : LinearIndependent k y := by
    apply LinearIndependent.of_comp (f.lead 2)
    rwa [show f.lead 2 ∘ y = l from funext leadY]
  letI := o.finite
  letI := finite_orderSpace V ρ 2
  have span : Submodule.span k (Set.range y) = orderSpace V ρ 2 := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact hy i
    · rw [finrank_span_eq_card lin,Fintype.card_fin,o.dim_second]
  exact ⟨x,y,⟨o,free,hx,leadX,hy,lin,span⟩,leadY⟩

theorem ChartOrders.exists_basis (o : ChartOrders V ρ) (f : Frame ρ)
    (free : FreeQuadrics (f.leading V 2)) :
    ∃ (x : Fin 3 → R) (y : Fin 4 → R), JetBasis V f x y := by
  let W := f.leading V 2
  have dim : finrank k W = 4 := o.leading_second f
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [dim]; decide)
  let b := Module.finBasisOfFinrankEq k W dim
  obtain ⟨x,y,S,_⟩ := o.lift_basis f free (fun i => (b i).val) (fun i => (b i).property)
    (b.linearIndependent.map' W.subtype W.ker_subtype)
  exact ⟨x,y,S⟩

/-- Two readings of order n with the same leading coefficient agree
to order n + 1 in the original ring. -/
theorem next_order (f : Frame ρ) {n : ℕ} {a b : R}
    (ha : a ∈ orderSpace V ρ n) (hb : b ∈ orderSpace V ρ n)
    (eq : f.lead n b = f.lead n a) : a - b ∈ orderSpace V ρ (n+1) := by
  have h := (orderSpace V ρ n).sub_mem ha hb
  exact ⟨h.1,(f.lead_eq_zero_iff h.2).mp (by rw [map_sub,eq,sub_self])⟩

namespace JetBasis
variable {f : Frame ρ} {x : Fin 3 → R} {y : Fin 4 → R} (S : JetBasis V f x y)
include S

theorem linear_read (A : Forms k 1) :
    aeval x A.val ∈ orderSpace V ρ 1 ∧ f.lead 1 (aeval x A.val) = A.val := by
  have h := evaluate_in x (orderSpace V ρ 1) S.parameters
    (show A.val.IsHomogeneous 1 from A.property)
  rw [pow_one] at h
  refine ⟨h,?_⟩
  rw [read_linear (f.lead 1) x (show A.val.IsHomogeneous 1 from A.property)]
  rw [show (fun i => f.lead 1 (x i)) = MvPolynomial.X from funext S.axes]
  exact aeval_X_left_apply A.val

theorem leading_span :
    Submodule.span k (Set.range (fun i => f.lead 2 (y i))) = f.leading V 2 := by
  unfold Frame.leading
  rw [← S.span,Submodule.map_span,← Set.range_comp'] <;> rfl

theorem leading_independent : LinearIndependent k (fun i => f.lead 2 (y i)) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin 4) =
    finrank k (Submodule.span k (Set.range (fun i => f.lead 2 (y i))))
  rw [S.leading_span,S.orders.leading_second f,Fintype.card_fin]

theorem nonpivot_span :
    Submodule.span k (Set.range (Sum.elim x y)) = orderSpace V ρ 1 := by
  let T := Submodule.span k (Set.range (Sum.elim x y))
  have sub : orderSpace V ρ 2 ≤ T := by
    rw [← S.span]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨Sum.inr i,rfl⟩)
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact S.parameters i
    | inr i => exact orderSpace_anti V ρ (by decide : 1 ≤ 2) (S.doubles i)
  intro w hw
  let A : Forms k 1 := ⟨f.lead 1 w,f.lead_homogeneous 1 w⟩
  obtain ⟨hu,eu⟩ := S.linear_read A
  have ht : aeval x A.val ∈ T := by
    have mem := evaluate_in x T (fun i => Submodule.subset_span ⟨Sum.inl i,rfl⟩)
      (show A.val.IsHomogeneous 1 from A.property)
    rwa [pow_one] at mem
  exact (T.sub_mem_iff_left ht).mp (sub (next_order f hw hu eu))

theorem all_span :
    Submodule.span k (Set.range (fun i : Option (Fin 3 ⊕ Fin 4) =>
      i.elim (1 : R) (Sum.elim x y))) = V := by
  let c (i : Option (Fin 3 ⊕ Fin 4)) := i.elim (1 : R) (Sum.elim x y)
  let T := Submodule.span k (Set.range c)
  have one : (1 : R) ∈ T := Submodule.subset_span ⟨none,rfl⟩
  have inc : orderSpace V ρ 1 ≤ T := by
    rw [← S.nonpivot_span]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨some i,rfl⟩)
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact S.orders.one
    | some i =>
      have h : Sum.elim x y i ∈ orderSpace V ρ 1 :=
        S.nonpivot_span.le (Submodule.subset_span (Set.mem_range_self i))
      exact h.1
  intro w hw
  have h : w - ρ w • (1 : R) ∈ orderSpace V ρ 1 := by
    refine ⟨V.sub_mem hw (V.smul_mem _ S.orders.one),?_⟩
    rw [pow_one]
    change ρ (w - ρ w • (1 : R)) = 0
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]
  exact (T.sub_mem_iff_left (T.smul_mem (ρ w) one)).mp (inc h)

/-- The pivot, parameters and doubles are independent over the original
field. Together with `all_span` this identifies the complete system. -/
theorem all_independent :
    LinearIndependent k (fun i : Option (Fin 3 ⊕ Fin 4) =>
      i.elim (1 : R) (Sum.elim x y)) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Option (Fin 3 ⊕ Fin 4)) =
    finrank k (Submodule.span k (Set.range (fun i : Option (Fin 3 ⊕ Fin 4) =>
      i.elim (1 : R) (Sum.elim x y))))
  rw [S.all_span,S.orders.dim]
  simp

variable [IsAlgClosed k] [IsDomain R]

theorem double_square :
    orderSpace V ρ 2 * orderSpace V ρ 2 = orderSpace (V*V) ρ 4 :=
  (S.orders.square_data f S.free).1

theorem square_rank :
    finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R) = 10 :=
  (S.orders.square_data f S.free).2

/-- Every second-order quadratic reading lies in the span of products of
sections vanishing at the mark. Match its degree-two and degree-three
jets successively, then use the exact order-four subspace. -/
theorem first_square :
    orderSpace V ρ 1 * orderSpace V ρ 1 = orderSpace (V*V) ρ 2 := by
  let P := orderSpace V ρ 1
  let U := orderSpace V ρ 2
  have sub : U ≤ P := orderSpace_anti V ρ (by decide : 1 ≤ 2)
  have two : (P * P).map (f.lead 2) = Forms k 2 := by
    have e := f.leading_exact_product V V 1 1
    rw [S.orders.leading_first f] at e
    exact e.trans (forms_product 1 1)
  have three : (P * U).map (f.lead 3) = Forms k 3 := by
    have e := f.leading_exact_product V V 1 2
    rw [S.orders.leading_first f] at e
    exact e.trans (cubics_full (f.leading_le V 2) (S.orders.leading_second f).ge S.free)
  refine le_antisymm (order_product V V ρ 1 1) ?_
  intro w hw
  obtain ⟨a,ha,ea⟩ := two.ge (f.lead_homogeneous 2 w)
  have first : w-a ∈ orderSpace (V*V) ρ 3 :=
    next_order f hw (order_product V V ρ 1 1 ha) ea
  obtain ⟨b,hb,eb⟩ := three.ge (f.lead_homogeneous 3 (w-a))
  have last : w-a-b ∈ orderSpace (V*V) ρ 4 :=
    next_order f first (order_product V V ρ 1 2 hb) eb
  have sub₁ : P*U ≤ P*P := mul_le_mul' le_rfl sub
  have sub₂ : U*U ≤ P*P := mul_le_mul' sub sub
  exact ((P*P : Submodule k R).sub_mem_iff_left ha).mp
    (((P*P : Submodule k R).sub_mem_iff_left (sub₁ hb)).mp (sub₂ (S.double_square.ge last)))

/-- For any double section, especially the fourth chosen coordinate,
its product with the pivot is quadratic in the seven nonpivot coordinates. -/
theorem pivot_product {t : R} (ht : t ∈ orderSpace V ρ 2) :
    ∃ Q : homogeneousSubmodule (Fin 3 ⊕ Fin 4) k 2,
      (1 : R)*t = aeval (Sum.elim x y) Q.val := by
  have h : (1 : R)*t ∈ orderSpace (V*V) ρ 2 :=
    ⟨Submodule.mul_mem_mul S.orders.one ht.1,by rw [one_mul]; exact ht.2⟩
  rw [← S.first_square,← pow_two,← S.nonpivot_span,← eval_power] at h
  obtain ⟨Q,hQ,valQ⟩ := h
  exact ⟨⟨Q,hQ⟩,valQ.symm⟩

end JetBasis
end FanoThreefolds.PanelE.GenusSixRecognition
