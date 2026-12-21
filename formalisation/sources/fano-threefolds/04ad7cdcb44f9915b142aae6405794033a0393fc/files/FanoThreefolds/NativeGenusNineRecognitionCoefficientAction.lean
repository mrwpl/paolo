import FanoThreefolds.NativeGenusNineRecognitionSymmetric

open Module
universe u v w
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym

variable {k : Type u} [Field k] {n m l : ℕ}
  {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]

/-- Apply a scalar matrix to a tuple of sections, or to their values in any algebra. -/
noncomputable def act (T : (Fin n → k) →ₗ[k] (Fin m → k)) (x : Fin n → V) (i : Fin m) : V :=
  ∑ j, T (Pi.single j 1) i • x j

theorem act_map (T : (Fin n → k) →ₗ[k] (Fin m → k)) (x : Fin n → V) (f : V →ₗ[k] W) :
    act T (f ∘ x) = f ∘ act T x := by
  funext i
  simp only [act,Function.comp_apply,map_sum,map_smul]

theorem act_scalar (T : (Fin n → k) →ₗ[k] (Fin m → k)) (x : Fin n → k) : act T x = T x := by
  have ex : ∑ j, x j • (Pi.single j 1 : Fin n → k) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  funext i
  conv_rhs => rw [← ex,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Pi.smul_apply]
  exact mul_comm _ _

theorem act_dual (T : (Fin n → k) →ₗ[k] (Fin m → k)) (x : Fin n → V) (f : Dual k V) :
    f ∘ act T x = T (f ∘ x) := (act_map T x f).symm.trans (act_scalar T _)

theorem vector_ext {x y : Fin n → V} (h : ∀ f : Dual k V, f ∘ x = f ∘ y) : x = y := by
  funext i
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun (h f) i)

theorem act_comp (S : (Fin m → k) →ₗ[k] (Fin l → k))
    (T : (Fin n → k) →ₗ[k] (Fin m → k)) (x : Fin n → V) :
    act S (act T x) = act (S.comp T) x := by
  apply vector_ext (k:=k)
  intro f
  rw [act_dual,act_dual,act_dual,LinearMap.comp_apply]

theorem act_inverse (e : (Fin n → k) ≃ₗ[k] (Fin m → k)) (x : Fin n → V) :
    act e.symm.toLinearMap (act e.toLinearMap x) = x := by
  apply vector_ext (k:=k)
  intro f
  rw [act_dual,act_dual]
  exact e.symm_apply_apply _

theorem act_surjective (T : (Fin n → k) →ₗ[k] (Fin m → k)) (x : Fin n → V)
    (h : LinearIndependent k (act T x)) : Function.Surjective T := by
  let a := Fintype.linearCombination k (act T x)
  have inj : Function.Injective a := linearIndependent_iff_injective_fintypeLinearCombination.mp h
  obtain ⟨b,hb⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  intro y
  let f := (Fintype.linearCombination k y).comp b
  refine ⟨f ∘ x, (act_dual T x f).symm.trans ?_⟩
  funext i
  have ha : a (Pi.single i 1) = act T x i :=
    (Fintype.linearCombination_apply_single k (act T x) i 1).trans (one_smul _ _)
  have eq : b (act T x i) = Pi.single i 1 := by
    rw [← ha]
    exact LinearMap.congr_fun hb _
  change Fintype.linearCombination k y (b (act T x i)) = _
  rw [eq,Fintype.linearCombination_apply_single,one_smul]

theorem act_li (e : (Fin n → k) ≃ₗ[k] (Fin n → k)) (x : Fin n → V)
    (h : LinearIndependent k x) : LinearIndependent k (act e.toLinearMap x) := by
  have inc : Submodule.span k (Set.range x) ≤
      Submodule.span k (Set.range (act e.toLinearMap x)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← congrFun (act_inverse e x) i]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  letI := Module.Finite.span_of_finite k (Set.finite_range (act e.toLinearMap x))
  apply linearIndependent_iff_card_le_finrank_span.mpr
  exact (linearIndependent_iff_card_eq_finrank_span.mp h).le.trans (Submodule.finrank_mono inc)

variable {D : Type v} [CommRing D] [Algebra k D]

theorem act_mul (T : (Fin n → k) →ₗ[k] (Fin m → k)) (c : D) (x : Fin n → D) :
    act T (c • x) = c • act T x := act_map T x (LinearMap.mulLeft k c)

theorem act_collapse (T : (Fin n → k) →ₗ[k] (Fin m → k)) (x : Fin m → V)
    (h : ∀ f : Dual k V, f ∘ x ∈ LinearMap.range T)
    (hinj : Function.Injective T) :
    ∃ z : Fin n → V, act T z = x := by
  obtain ⟨b,hb⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨act b x,vector_ext (k:=k) ?_⟩
  intro f
  rw [act_dual,act_dual]
  obtain ⟨u,hu⟩ := h f
  rw [← hu,show b (T u) = u from LinearMap.congr_fun hb _]

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
