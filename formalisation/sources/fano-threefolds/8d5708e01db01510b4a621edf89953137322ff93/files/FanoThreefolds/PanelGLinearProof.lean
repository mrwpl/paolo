import FanoThreefolds.PanelGLinearTarget

universe u v w i j

namespace FanoThreefolds.PanelG

theorem linearKernelBounds_proved : LinearKernelBounds.{u,v,w} := by
  intro k _ V _ _ _ W _ _ _ f
  have rank := LinearMap.finrank_range_add_finrank_ker f
  have bound : Module.finrank k (LinearMap.range f) ≤ Module.finrank k W :=
    (LinearMap.range f).finrank_le
  refine ⟨rank, by omega, ?_⟩
  intro strict
  obtain ⟨x, hx, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) strict)
  exact ⟨x, ne, LinearMap.mem_ker.mp hx⟩

theorem linearFiniteAvoidance_proved : LinearFiniteAvoidance.{u,v,j} := by
  intro k _ _ V _ _ J _ B proper
  exact Submodule.exists_forall_notMem_of_forall_ne_top B proper

theorem linearRelativeAvoidance_proved : LinearRelativeAvoidance.{u,v,j} := by
  intro k _ _ V _ _ P J _ B positive misses
  letI : Nontrivial P := Module.nontrivial_of_finrank_pos positive
  have proper (t : J) : (B t).comap P.subtype ≠ ⊤ := by
    intro eqn
    apply misses t
    intro v hv
    let x : P := ⟨v, hv⟩
    have hx : x ∈ (B t).comap P.subtype := by rw [eqn]; trivial
    exact Submodule.mem_comap.mp hx
  -- Adding the zero submodule gives a nonzero output even when J is empty.
  let forbidden : Option J → Submodule k P
    | none => ⊥
    | some t => (B t).comap P.subtype
  have strict : ∀ q, forbidden q ≠ ⊤
    | none => bot_ne_top
    | some t => proper t
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top forbidden strict
  have xne : x ≠ 0 := by
    intro eqn
    apply hx none
    simpa only [eqn] using (forbidden none).zero_mem
  refine ⟨proper, x.val, x.property, fun hz => xne (Subtype.ext hz), ?_⟩
  intro t h
  exact hx (some t) (Submodule.mem_comap.mpr h)

theorem linearSimultaneousKernels_proved : LinearSimultaneousKernels.{u,v,w,i,j} := by
  intro k _ V _ _ _ I _ W _ _ _ f
  let P : Submodule k V := ⨅ a, LinearMap.ker (f a)
  let F : V →ₗ[k] ((a : I) → W a) := LinearMap.pi f
  have ker : LinearMap.ker F = P := LinearMap.ker_pi f
  have prod : Module.finrank k ((a : I) → W a) = ∑ a, Module.finrank k (W a) :=
    Module.finrank_pi_fintype k
  obtain ⟨_, bound, hit⟩ := linearKernelBounds_proved k V ((a : I) → W a) F
  rw [prod, ker] at bound
  refine ⟨bound, ?_, ?_⟩
  · intro strict
    have smaller : Module.finrank k ((a : I) → W a) < Module.finrank k V := by
      rw [prod]
      exact strict
    obtain ⟨x, ne, hx⟩ := hit smaller
    exact ⟨x, ne, fun a => congrFun hx a⟩
  · intro _ J _ B strict misses
    have positive : 0 < Module.finrank k P := lt_of_lt_of_le (Nat.sub_pos_of_lt strict) bound
    obtain ⟨_, x, mem, ne, avoids⟩ :=
      linearRelativeAvoidance_proved k V P J B positive misses
    have van (a : I) : f a x = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf (fun a => LinearMap.ker (f a))).mp mem a)
    exact ⟨x, ne, van, avoids⟩

/-- Dimension tests on the actual intersections give an avoiding vector for a single restriction
map. The nonzero requirement also holds when the forbidden family is empty. -/
theorem linearKernelVector_avoiding_of_rankTests
    {k : Type u} [Field k] [Infinite k]
    {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : V →ₗ[k] W) (strict : Module.finrank k W < Module.finrank k V)
    {J : Type j} [Finite J] (B : J → Submodule k V)
    (cuts : ∀ t, Module.finrank k (LinearMap.ker f ⊓ B t : Submodule k V) <
      Module.finrank k (LinearMap.ker f)) :
    ∃ x : V, f x = 0 ∧ x ≠ 0 ∧ ∀ t, x ∉ B t := by
  have positive : 0 < Module.finrank k (LinearMap.ker f) := lt_of_lt_of_le
    (Nat.sub_pos_of_lt strict) (linearKernelBounds_proved k V W f).2.1
  have proper (t : J) : ¬ LinearMap.ker f ≤ B t := by
    intro le
    have h := cuts t
    rw [inf_eq_left.mpr le] at h
    exact (Nat.lt_irrefl _) h
  obtain ⟨_, x, mem, ne, avoid⟩ :=
    linearRelativeAvoidance_proved k V (LinearMap.ker f) J B positive proper
  exact ⟨x, LinearMap.mem_ker.mp mem, ne, avoid⟩

theorem linearAvoidanceStatement_proved : LinearAvoidanceStatement.{u,v,w,i,j} :=
  ⟨linearKernelBounds_proved, linearFiniteAvoidance_proved, linearRelativeAvoidance_proved,
    linearSimultaneousKernels_proved⟩

end FanoThreefolds.PanelG
