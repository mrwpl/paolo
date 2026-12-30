import Mathlib.Topology.Connected.Basic

/-! If a map is constant on every member of a finite closed cover of
a connected set, all constants coincide. We use the closed separation
by members with and without the initial value. -/
namespace RationalCurves.EveryPoint

theorem detects_motion {S X : Type*} [TopologicalSpace S] {Y : Set S} (hY : IsPreconnected Y)
    {I : Type*} [Finite I] (T : I → Set S) (hT : ∀ i, IsClosed (T i))
    (h : (⋃ i, T i) = Y) (f : S → X) {a b : S} (ha : a ∈ Y) (hb : b ∈ Y)
    (hn : f a ≠ f b) :
    ∃ i, ¬ ∃ x : X, ∀ p ∈ T i, f p = x := by
  classical
  by_contra hex

  have const (i) : ∃ x : X, ∀ p ∈ T i, f p = x := by
    exact not_not.mp fun e => hex ⟨i,e⟩
  choose c hc using const
  let U := ⋃ i : {i // c i = f a}, T i.1
  let V := ⋃ i : {i // c i ≠ f a}, T i.1
  have hu : IsClosed U := isClosed_iUnion_of_finite (fun i => hT i.1)
  have hv : IsClosed V := isClosed_iUnion_of_finite (fun i => hT i.1)
  have cov : Y ⊆ U ∪ V := by
    rw [← h]
    intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    by_cases he : c i = f a
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i,he⟩,hi⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,he⟩,hi⟩)
  have H₁ : ∀ z ∈ U, f z = f a := by
    intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact (hc i.1 z hi).trans i.2
  have H₂ : ∀ z ∈ V, f z ≠ f a := by
    intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact fun e => i.2 ((hc i.1 z hi).symm.trans e)
  have aU := (cov ha).resolve_right (fun ha' => H₂ _ ha' rfl)
  have bV := (cov hb).resolve_left (fun hb' => hn (H₁ _ hb').symm)
  obtain ⟨z,_,zu,zv⟩ := isPreconnected_closed_iff.mp hY U V hu hv cov ⟨a,ha,aU⟩ ⟨b,hb,bV⟩
  exact H₂ z zv (H₁ z zu)
end RationalCurves.EveryPoint
