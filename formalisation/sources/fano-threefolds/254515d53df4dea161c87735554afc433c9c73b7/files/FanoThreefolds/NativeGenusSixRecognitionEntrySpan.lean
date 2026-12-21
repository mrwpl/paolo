import FanoThreefolds.NativeGenusSixRecognitionBinaryQuintic

/-! The ten entries contain a pivot, at least two independent first jets
and at least three independent doubles. In the binary case the additional
double is forced by the quintic obstruction. -/

open Module
open scoped Pointwise

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition.PluckerFrame

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ} (P : PluckerFrame V f)

abbrev entrySpan := Submodule.span k (Set.range P.entries)

theorem entry_le : P.entrySpan ≤ V :=
  Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact P.entries_mem i)

theorem entry_mem (i) : P.entries i ∈ P.entrySpan := Submodule.subset_span (Set.mem_range_self i)

theorem left_entry (i) : P.U i ∈ orderSpace P.entrySpan ρ 1 := by
  refine ⟨?_,(P.left.mem i).2⟩
  fin_cases i
  · exact P.entry_mem 1
  · exact P.entry_mem 2
  · exact P.entry_mem 3

theorem right_entry (i) : P.T i ∈ orderSpace P.entrySpan ρ 1 := by
  refine ⟨?_,(P.right.mem i).2⟩
  fin_cases i
  · exact P.entry_mem 4
  · exact P.entry_mem 5
  · exact P.entry_mem 6

theorem tail_entry (i) : P.tail i ∈ orderSpace P.entrySpan ρ 2 := by
  refine ⟨?_,(P.tail_mem i).2⟩
  fin_cases i
  · exact P.entry_mem 9
  · exact P.entrySpan.neg_mem_iff.mp (show -P.y 2 ∈ P.entrySpan from P.entry_mem 8)
  · exact P.entry_mem 7

theorem tail_in_entries : P.tailSpan ≤ orderSpace P.entrySpan ρ 2 :=
  Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact P.tail_entry i)

theorem tail_rank : finrank k P.tailSpan = 3 :=
  (finrank_span_eq_card P.tail_independent).trans (Fintype.card_fin 3)

theorem pivot_outside : orderSpace P.entrySpan ρ 1 < P.entrySpan := by
  refine lt_of_le_not_ge (orderSpace_le _ _ _) ?_
  intro le
  have high := (le (show P.w ∈ P.entrySpan from P.entry_mem 0)).2
  rw [pow_one] at high
  exact one_ne_zero (P.value.symm.trans (RingHom.mem_ker.mp high))

variable [CharZero k] [IsAlgClosed k]

private theorem extra_double {l m : PlaneRing k} (nm : m ≠ 0)
    (a : P.A = ![m,-l,0]) (b : P.B = ![0,m,-l]) :
    P.tailSpan < orderSpace P.entrySpan ρ 2 := by
  refine lt_of_le_not_ge P.tail_in_entries ?_
  intro sub
  have more {r : R} (hr : r ∈ orderSpace P.entrySpan ρ 1)
      (zero : f.lead 1 r = 0) : r ∈ P.tailSpan :=
    sub ⟨hr.1,(f.lead_eq_zero_iff hr.2).mp zero⟩
  refine P.binary_escape nm (by simp [a]) (by simp [b]) (by simp [b])
    (more (P.right_entry 0) ?_) (sub (next_order f (P.right_entry 1) (P.left_entry 0) ?_))
    (sub (next_order f (P.right_entry 2) (P.left_entry 1) ?_)) (more (P.left_entry 2) ?_)
  · simp [P.right.leading,b]
  · simp [P.left.leading,P.right.leading,a,b]
  · simp [P.left.leading,P.right.leading,a,b]
  · simp [P.left.leading,a]

/-- At least seven independent readings occur among the ten entries.
The eighth may already occur there in the ordinary case. -/
theorem entry_rank : 7 ≤ finrank k P.entrySpan := by
  let E := P.entrySpan
  have : FiniteDimensional k E := FiniteDimensional.span_of_finite k (Set.finite_range P.entries)
  letI := finite_orderSpace E ρ 1
  letI := finite_orderSpace E ρ 2
  letI : FiniteDimensional k (f.leading E 1) := by unfold Frame.leading; infer_instance
  have first (i) : P.A i ∈ f.leading E 1 := ⟨P.U i,P.left_entry i,P.left.leading i⟩
  have start : finrank k (orderSpace E ρ 1) < finrank k E :=
    Submodule.finrank_lt_finrank_of_lt P.pivot_outside
  have ranks : finrank k (f.leading E 1) + finrank k (orderSpace E ρ 2) =
      finrank k (orderSpace E ρ 1) := f.leading_rank E 1
  change 7 ≤ finrank k E
  rcases P.rows.position with full | ⟨l,hl,m,hm,nl,out,a,b⟩
  · have sub : Ternary.supportSpace P.A ≤ f.leading E 1 :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact first i)
    have one : 3 ≤ finrank k (f.leading E 1) :=
      ((finrank_span_eq_card full).trans (Fintype.card_fin 3)).ge.trans
        (Submodule.finrank_mono sub)
    have two : 3 ≤ finrank k (orderSpace E ρ 2) :=
      P.tail_rank.ge.trans (Submodule.finrank_mono P.tail_in_entries)
    omega
  · have ml : m ∈ f.leading E 1 := by simpa [a] using first 0
    have ll : l ∈ f.leading E 1 := by simpa [a] using (f.leading E 1).neg_mem (first 1)
    have one : 2 ≤ finrank k (f.leading E 1) :=
      (Ternary.span_pair_rank nl out).ge.trans
        (Submodule.finrank_mono (Ternary.span_le_two ml ll))
    have nm : m ≠ 0 := fun h => out (by rw [h]; exact Submodule.zero_mem _)
    have two : finrank k P.tailSpan < finrank k (orderSpace E ρ 2) :=
      Submodule.finrank_lt_finrank_of_lt (P.extra_double nm a b)
    rw [P.tail_rank] at two
    omega

/-- Add one original section in the vertex slot. The resulting eleven
coordinates span all eight sections whether the first ten have rank
seven or eight. -/
theorem complete_coordinates :
    ∃ z ∈ V, Submodule.span k (Set.range (P.coordinates z)) = V := by
  letI := P.basis.orders.finite
  by_cases full : P.entrySpan = V
  · refine ⟨P.y 0,(P.basis.doubles 0).1,?_⟩
    rw [coordinates,Fin.range_cons,Submodule.span_insert]
    have sub : Submodule.span k {P.y 0} ≤ P.entrySpan :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (full.ge (P.basis.doubles 0).1)
    exact (sup_eq_right.mpr sub).trans full
  have proper : P.entrySpan < V := lt_of_le_of_ne P.entry_le full
  have lo := P.entry_rank
  have lt := Submodule.finrank_lt_finrank_of_lt proper
  have : FiniteDimensional k P.entrySpan :=
    FiniteDimensional.span_of_finite k (Set.finite_range P.entries)
  obtain ⟨z,hz,nz⟩ := Ternary.outside V P.entrySpan lt
  refine ⟨z,hz,?_⟩
  rw [coordinates,Fin.range_cons,Submodule.span_insert]
  have sub : Submodule.span k {z} ⊔ P.entrySpan ≤ V :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hz) P.entry_le
  have strict : P.entrySpan < Submodule.span k {z} ⊔ P.entrySpan := by
    refine lt_of_le_not_ge le_sup_right ?_
    intro le
    exact nz (le ((show Submodule.span k {z} ≤ Submodule.span k {z} ⊔ P.entrySpan
      from le_sup_left) (Submodule.subset_span (by simp))))
  have rank := Submodule.finrank_lt_finrank_of_lt strict
  have high : 8 ≤ finrank k ↥(Submodule.span k {z} ⊔ P.entrySpan) :=
    Nat.succ_le_of_lt (lt_of_le_of_lt lo rank)
  exact Submodule.eq_of_le_of_finrank_le sub (P.basis.orders.dim.le.trans high)

end FanoThreefolds.PanelE.GenusSixRecognition.PluckerFrame
