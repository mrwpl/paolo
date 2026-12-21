import FanoThreefolds.NativeGenusTwelveRecognitionRankDrop
import FanoThreefolds.NativeGenusTwelveRecognitionExteriorDivision
import FanoThreefolds.NativeGenusTwelveRecognitionQuinticGrowth

/-! Three relations with linear coefficients. Rank drop on the plane
supplies a relation using only two independent linear forms. -/

open Module MvPolynomial
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.CubicPair
open Exterior

variable {k : Type u} [Field k] {W : Submodule k (PlaneRing k)}

private theorem linear_rank (k : Type u) [Field k] : finrank k (Forms k 1) = 3 := by
  rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

theorem relations {w : Fin 4 → PlaneRing k} (mem : ∀ i, w i ∈ W)
    (bounds : finrank k (Forms k 1 * W : Submodule k (PlaneRing k)) = 9) :
    ∃ K : Submodule k (Fin 4 → PlaneRing k), FiniteDimensional k K ∧ 3 ≤ finrank k K ∧
      ∀ p ∈ K, (∀ i, p i ∈ Forms k 1) ∧ pairing p w = 0 := by
  let T := Fin 4 → Forms k 1
  let R : T →ₗ[k] (Fin 4 → PlaneRing k) :=
    LinearMap.pi fun i => (Forms k 1).subtype.comp (LinearMap.proj i)
  have inh : Function.Injective R := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  let F : T →ₗ[k] PlaneRing k :=
    { toFun := fun p => pairing (R p) w
      map_add' := by
        intro a b
        simp only [pairing,map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        simp only [pairing,map_smul,Pi.smul_apply,smul_mul_assoc,Finset.smul_sum,
          RingHom.id_apply] }
  have inc : LinearMap.range F ≤ Forms k 1 * W := by
    rintro _ ⟨p,rfl⟩
    change (∑ i, (p i).val * w i) ∈ (Forms k 1 * W : Submodule k (PlaneRing k))
    exact Submodule.sum_mem _ (fun i _ => Submodule.mul_mem_mul (p i).property (mem i))
  letI : FiniteDimensional k (Forms k 1 * W : Submodule k (PlaneRing k)) :=
    Module.finite_of_finrank_pos (by rw [bounds]; decide)
  have high := (Submodule.finrank_mono inc).trans bounds.le
  let J := R.comp (LinearMap.ker F).subtype
  let K := LinearMap.range J
  have rank : finrank k T = 12 := by
    change finrank k (Fin 4 → Forms k 1) = 12
    rw [Module.finrank_pi_fintype]
    simp [linear_rank]
  have low : 3 ≤ finrank k (LinearMap.ker F) := by
    have := F.finrank_range_add_finrank_ker
    omega
  have same : finrank k K = finrank k (LinearMap.ker F) :=
    LinearMap.finrank_range_of_inj (f := J) (inh.comp (LinearMap.ker F).subtype_injective)
  refine ⟨K,inferInstance,low.trans same.ge,?_⟩
  rintro _ ⟨p,rfl⟩
  exact ⟨fun i => (p.val i).property,LinearMap.mem_ker.mp p.property⟩

private theorem dropped [IsAlgClosed k]
    (K : Submodule k (Fin 4 → PlaneRing k)) [FiniteDimensional k K]
    (rank : 3 ≤ finrank k K) (linear : ∀ p ∈ K, ∀ i, p i ∈ Forms k 1) :
    ∃ p ∈ K, p ≠ 0 ∧ ∃ s : Fin 3 → k, s ≠ 0 ∧ ∀ i, aeval s (p i) = 0 := by
  let e := Fin.castLEEmb rank
  let L : Fin 3 → Fin 4 → PlaneRing k := fun i => (finBasis k K (e i)).val
  have m (i) : L i ∈ K := (finBasis k K (e i)).property
  have ind : LinearIndependent k L :=
    ((finBasis k K).linearIndependent.comp e e.injective).map' K.subtype (Submodule.ker_subtype _)
  have vanished (i j) : aeval (0 : Fin 3 → k) (L i j) = 0 := by
    rw [aeval_zero,Algebra.algebraMap_self_apply,constantCoeff_eq]
    exact (show IsHomogeneous (L i j) 1 from linear _ (m i) j).coeff_eq_zero (by simp)
  obtain ⟨s,ns,c,nc,atlast,atfirst⟩ := RankDrop.rectangular (m := 2)
    (fun i j => L j i.succ) (fun j => L j 0)
    (fun i j => vanished j i.succ) (fun j => vanished j 0)
  let p := ∑ i, c i • L i
  have nz : p ≠ 0 := fun h => nc (funext (Fintype.linearIndependent_iff.mp ind c h))
  refine ⟨p,K.sum_mem (fun i _ => K.smul_mem _ (m i)),nz,s,ns,?_⟩
  have eval (i : Fin 4) : aeval s (p i) = ∑ j, aeval s (L j i)*c j := by
    simp only [p,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,mul_comm]
  intro i
  rw [eval]
  refine Fin.cases ?_ ?_ i
  · exact atfirst
  · exact atlast

private theorem not_one {w p : Fin 4 → PlaneRing k}
    (ind : LinearIndependent k w) (nz : p ≠ 0) (rel : pairing p w = 0)
    {a : PlaneRing k} (na : a ≠ 0) : ∃ i, p i ∉ Submodule.span k {a} := by
  by_contra! h
  choose c hc using fun i => Submodule.mem_span_singleton.mp (h i)
  have zero : ∑ i, c i • w i = 0 := by
    apply mul_left_cancel₀ na
    rw [mul_zero,← rel,pairing,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hc i,mul_smul_comm,smul_mul_assoc]
  have z := Fintype.linearIndependent_iff.mp ind _ zero
  exact nz (funext fun i => (hc i).symm.trans (by rw [z i,zero_smul,Pi.zero_apply]))

private theorem two_entries {p w : Fin 4 → PlaneRing k} {s : Fin 3 → k}
    (ind : LinearIndependent k w) (nz : p ≠ 0) (rel : pairing p w = 0)
    (ns : s ≠ 0) (zero : ∀ i, aeval s (p i) = 0) (m : ∀ i, p i ∈ Forms k 1) :
    ∃ a ∈ Forms k 1, ∃ b ∈ Forms k 1, b ≠ 0 ∧ a ∉ Submodule.span k {b} ∧
      ∀ i, ∃ c d : k, c • a + d • b = p i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have ni : p i ≠ 0 := hi
  obtain ⟨j,hj⟩ := not_one ind nz rel ni
  have pair : LinearIndependent k ![p j,p i] :=
    linearIndependent_fin2.mpr ⟨ni,fun c h => hj (Submodule.mem_span_singleton.mpr ⟨c,h⟩)⟩
  have r := finrank_span_eq_card pair
  rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at r
  let D := Forms k 1 ⊓ LinearMap.ker (aeval s).toLinearMap
  have u (l) : p l ∈ D := ⟨m l,LinearMap.mem_ker.mpr (zero l)⟩
  letI : FiniteDimensional k D := Submodule.finiteDimensional_of_le
    (show D ≤ Forms k 1 from inf_le_left)
  have strict : D < Forms k 1 := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    apply ns
    funext l
    have h : MvPolynomial.X l ∈ D := eq.ge (isHomogeneous_X k l)
    have v : aeval s (MvPolynomial.X l) = 0 := LinearMap.mem_ker.mp h.2
    exact (aeval_X (R := k) s l).symm.trans v
  have dim := Submodule.finrank_lt_finrank_of_lt strict
  rw [linear_rank] at dim
  have le : Submodule.span k ({p j,p i} : Set (PlaneRing k)) ≤ D := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_insert_iff.mp hv with h|h
    · exact h.symm ▸ u j
    · exact (Set.mem_singleton_iff.mp h).symm ▸ u i
  have eq := Submodule.eq_of_le_of_finrank_le le (by rw [r]; exact Nat.le_of_lt_succ dim)
  exact ⟨p j,m j,p i,m i,ni,hj,fun l => Submodule.mem_span_pair.mp (eq.ge (u l))⟩

private theorem unpack {p w : Fin 4 → PlaneRing k} {a b : PlaneRing k}
    (mem : ∀ i, w i ∈ W) (ind : LinearIndependent k w)
    (nz : p ≠ 0) (rel : pairing p w = 0)
    (nb : b ≠ 0) (dis : a ∉ Submodule.span k {b})
    (span : ∀ i, ∃ c d : k, c • a + d • b = p i) :
    ∃ r ∈ W, ∃ t ∈ W, LinearIndependent k ![r,t] ∧ a*r + b*t = 0 := by
  choose c d eq using span
  let L := Fintype.linearCombination k w
  have inside (u : Fin 4 → k) : L u ∈ W := by
    rw [show L u = ∑ i, u i • w i from Fintype.linearCombination_apply _ _ _]
    exact W.sum_mem fun i _ => W.smul_mem _ (mem i)
  have e : a*L c + b*L d = 0 := by
    rw [← rel,pairing]
    simp only [L,Fintype.linearCombination_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← eq,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
  have nc : L c ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := not_one ind nz rel nb
    have cz : c = 0 := ind.fintypeLinearCombination_injective (h.trans (map_zero L).symm)
    apply hi
    rw [← eq,cz,Pi.zero_apply,zero_smul,zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have nt : L d ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at e
    have z := (mul_eq_zero.mp e).resolve_right nc
    exact dis (by rw [z]; exact Submodule.zero_mem _)
  refine ⟨L c,inside c,L d,inside d,linearIndependent_fin2.mpr ⟨nt,?_⟩,e⟩
  intro t ht
  change t • L d = L c at ht
  have tn : t ≠ 0 := fun h => nc (ht.symm.trans (by rw [h,zero_smul]))
  have hinv : t⁻¹ • L c = L d := by rw [← ht,inv_smul_smul₀ tn]
  have line : a + t⁻¹ • b = 0 := by
    apply mul_right_cancel₀ nc
    rw [add_mul,smul_mul_assoc,zero_mul,← mul_smul_comm,hinv,e]
  exact dis (Submodule.mem_span_singleton.mpr
    ⟨-t⁻¹,by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left line).symm⟩)

private theorem extend {n : ℕ} (rank : finrank k W = 4) (less : n < 4)
    (v : Fin n → PlaneRing k) (mem : ∀ i, v i ∈ W) (ind : LinearIndependent k v) :
    ∃ x : PlaneRing k, (∀ i, (Fin.cons x v : Fin (n+1) → PlaneRing k) i ∈ W) ∧
      LinearIndependent k (Fin.cons x v : Fin (n+1) → PlaneRing k) := by
  have eq := finrank_span_eq_card ind
  rw [Fintype.card_fin] at eq
  letI : FiniteDimensional k (Submodule.span k (Set.range v)) :=
    Module.Finite.of_fg (Submodule.fg_span (Set.finite_range v))
  obtain ⟨a,ha,na⟩ := pick_outside W (Submodule.span k (Set.range v))
    (by rw [eq,rank]; exact less)
  refine ⟨a,?_,linearIndependent_finCons.mpr ⟨ind,na⟩⟩
  intro i
  refine Fin.cases ?_ ?_ i
  · exact ha
  · intro j
    exact mem j

/-- After a change of basis, a row of the linear relations is supported
on precisely the last two columns. -/
theorem binary_row [IsAlgClosed k] (rank : finrank k W = 4)
    (bounds : finrank k (Forms k 1 * W : Submodule k (PlaneRing k)) = 9) :
    ∃ (w : Fin 4 → PlaneRing k) (a b : PlaneRing k),
      (∀ i, w i ∈ W) ∧ LinearIndependent k w ∧
      a ∈ Forms k 1 ∧ b ∈ Forms k 1 ∧ b ≠ 0 ∧ a ∉ Submodule.span k {b} ∧
      a*w 2 + b*w 3 = 0 := by
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [rank]; decide)
  let e := Module.finBasisOfFinrankEq k W rank
  let v := W.subtype ∘ e
  have mv (i) : v i ∈ W := (e i).property
  have iv : LinearIndependent k v := e.linearIndependent.map' W.subtype (Submodule.ker_subtype _)
  obtain ⟨K,fK,rK,hK⟩ := relations mv bounds
  letI := fK
  obtain ⟨p,hp,nz,s,ns,van⟩ := dropped K rK (fun q hq => (hK q hq).1)
  obtain ⟨a,ha,b,hb,nb,dis,span⟩ := two_entries iv nz (hK _ hp).2 ns van (hK _ hp).1
  obtain ⟨r,hr,t,ht,ind,eq⟩ := unpack mv iv nz (hK _ hp).2 nb dis span
  obtain ⟨y,my,iy⟩ := extend rank (by decide : 2 < 4) ![r,t]
    (by intro i; fin_cases i <;> first | exact hr | exact ht) ind
  obtain ⟨x,mx,ix⟩ := extend rank (by decide : 3 < 4) _ my iy
  exact ⟨Fin.cons x (Fin.cons y ![r,t] : Fin 3 → PlaneRing k),a,b,mx,ix,ha,hb,nb,dis,eq⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition.CubicPair
