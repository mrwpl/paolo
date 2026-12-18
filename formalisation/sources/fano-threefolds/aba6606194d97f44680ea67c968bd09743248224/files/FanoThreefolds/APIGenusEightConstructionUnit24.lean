import FanoThreefolds.APIGenusEightConstructionUnit23

open MvPolynomial
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Jets
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m : ℕ}

/-- Select one rational basis shortening for a finite collection of polynomial charts. -/
theorem simultaneous_shortening [CharZero k] {ι : Type*} [Fintype ι] (σ : ι → Type*) [∀ t, Fintype (σ t)]
    (v : ∀ t, V →ₗ[k] MvPolynomial (σ t) k) (L : Fin (m+1) → V)
    (reg : ∀ t (x : σ t → k), (∀ i, eval x (v t (L i)) = 0) → ∃ e : Fin (m+1) ↪ σ t, (Matrix.of fun a b => eval x (pderiv (e a) (v t (L b)))).det ≠ 0) :
    ∃ s : Fin m → k, ∀ t (x : σ t → k), (∀ i, eval x (v t (shorter L s i)) = 0) → ∃ e : Fin m ↪ σ t, (Matrix.of fun a b => eval x (pderiv (e a) (v t (shorter L s b)))).det ≠ 0 := by
  classical
  choose p hp hgood using fun t => shortening_poly ((v t) ∘ L) (reg t)
  obtain ⟨s,hs⟩ := simultaneous p hp
  refine ⟨s,fun t => ?_⟩
  simpa only [shorter,map_sub,map_smul,Function.comp_apply] using hgood t s (hs t)

theorem span_shorten {σ : Type*} (f : Fin (m+1) → MvPolynomial σ k) (s : Fin m → k) :
    Ideal.span (Set.range f) = Ideal.span (Set.range (shorter f s)) ⊔ Ideal.span {f 0} := by
  let J := Ideal.span (Set.range (shorter f s)) ⊔ Ideal.span {f 0}
  apply le_antisymm
  · apply Ideal.span_le.mpr; rintro _ ⟨i,rfl⟩
    change f i ∈ J
    have h0 : f 0 ∈ J := (le_sup_right : Ideal.span {f 0} ≤ J) (Ideal.subset_span (Set.mem_singleton _))
    refine Fin.cases (motive := fun i => f i ∈ J) h0 (fun j => ?_) i
    have hj : shorter f s j ∈ J := (le_sup_left : Ideal.span (Set.range (shorter f s)) ≤ J) (Ideal.subset_span (Set.mem_range_self j))
    simpa only [shorter,sub_add_cancel] using J.add_mem hj (Submodule.smul_of_tower_mem J (s j) h0)
  · apply sup_le
    · apply Ideal.span_le.mpr; rintro _ ⟨i,rfl⟩; exact (Ideal.span (Set.range f)).sub_mem (Ideal.subset_span (Set.mem_range_self i.succ)) (Submodule.smul_of_tower_mem _ (s i) (Ideal.subset_span (Set.mem_range_self 0)))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_range_self 0)))
end FanoThreefolds.PanelE.API20261208.GenusEight.Jets
