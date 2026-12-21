import FanoThreefolds.NativeGenusTwelveRecognitionRankDrop
import FanoThreefolds.NativeGenusTwelveRecognitionJetCalculus
import FanoThreefolds.NativeGenusTwelveRecognitionModel

/-! No relation among the three seven-dimensional systems of exterior
products. A relation with coefficient rows p would force a common
isotropic four-space. The resulting three by four pencil drops rank. -/

open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Contractions
open GenusTwelve (Form)
variable {k : Type u} [Field k]
noncomputable section

private theorem drop [IsAlgClosed k]
    (H : Fin 3 → (Fin 4 → k) →ₗ[k] (Fin 3 → k)) :
    ∃ t : Fin 3 → k, t ≠ 0 ∧ ¬ Function.Surjective (∑ i, t i • H i) := by
  let M (j : Fin 4) (r : Fin 3) : MvPolynomial (Fin 3) k :=
    ∑ i : Fin 3, X i * C (H i (Pi.single j 1) r)
  obtain ⟨t,nt,c,nc,rows,row⟩ :=
    RankDrop.rectangular (m := 2) (fun j => M j.succ) (M 0)
      (by intros; simp [M]) (by intros; simp [M])
  let A := ∑ i, t i • H i
  have relation (j : Fin 4) : ∑ r, A (Pi.single j 1) r * c r = 0 := by
    have e : ∑ r, aeval t (M j r)*c r = 0 := Fin.cases row rows j
    simpa only [M,A,map_sum,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e
  have all (v : Fin 4 → k) : ∑ r, A v r * c r = 0 := by
    have eq : A v = ∑ j, v j • A (Pi.single j 1) := by
      have basis : (∑ j, v j • (Pi.single j 1 : Fin 4 → k)) = v := by
        funext i
        simp [Pi.single_apply,Finset.sum_apply,mul_ite]
      exact (congrArg A basis.symm).trans (by rw [map_sum]; simp only [map_smul])
    simp only [eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum,relation,mul_zero]
  refine ⟨t,nt,fun sur => nc ?_⟩
  funext i
  obtain ⟨v,hv⟩ := sur (Pi.single i 1)
  have eq := all v
  change A v = Pi.single i 1 at hv
  rw [hv] at eq
  simpa [Pi.single_apply,ite_mul] using eq

abbrev Vec (k : Type u) := Fin 7 → k
variable (B : GenusTwelve.Net k)

def matrix (t : Fin 3 → k) : Form k := ∑ i, t i • B i

def cyclic (p : Fin 3 → Vec k) (i j l : Fin 7) : k :=
  ∑ r, (B r i j * p r l + B r j l * p r i + B r l i * p r j)

def domain (p : Fin 3 → Vec k) := LinearMap.ker (Matrix.of p).mulVecLin

def rows (p : Fin 3 → Vec k) := Submodule.span k (Set.range p)

private theorem add_dim (p : Fin 3 → Vec k) :
    finrank k (rows p) + finrank k (domain p) = 7 := by
  have r : (Matrix.of p).rank = finrank k (rows p) :=
    Matrix.rank_eq_finrank_span_row (Matrix.of p)
  have e := (Matrix.of p).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at e
  rw [← r]
  exact e

private theorem multiply (p : Fin 3 → Vec k)
    (rel : ∀ i j l, cyclic B p i j l = 0)
    (l : Fin 7) (x : Vec k) (hx : x ∈ domain p) :
    (matrix B (fun r => p r l)).mulVecLin x ∈ rows p := by
  let c (r) := ∑ j, B r j l*x j
  have eq : (matrix B (fun r => p r l)).mulVecLin x =
      ∑ r, (-c r) • p r := by
    funext i
    have h : (∑ j, cyclic B p i j l * x j) = 0 := by simp [rel]
    simp only [cyclic,Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    simp only [matrix,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,
      Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_comm]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h
    have vanish : ∑ j, p r j*x j = 0 := congrFun (LinearMap.mem_ker.mp hx) r
    have extra : ∑ j, B r l i * (p r j*x j) = 0 := by
      rw [← Finset.mul_sum,vanish,mul_zero]
    have hsub : (∑ j, p r l * B r i j * x j) - (-c r) * p r i =
        ((∑ j, p r l * B r i j * x j) - (-c r) * p r i) +
        ∑ j, B r l i * (p r j*x j) := by rw [extra,add_zero]
    rw [hsub]
    simp only [c,neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

private theorem act (t : Fin 3 → k) (x : Vec k) :
    (matrix B t).mulVecLin x = ∑ r, t r • (B r).mulVecLin x := by
  funext i
  simp only [matrix,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_apply,Pi.smul_apply,mul_assoc]
  exact Finset.sum_comm

private theorem multiply_range (p : Fin 3 → Vec k)
    (rel : ∀ i j l, cyclic B p i j l = 0)
    (t : Fin 3 → k) (ht : t ∈ LinearMap.range (Matrix.of p).mulVecLin) :
    (domain p).map (matrix B t).mulVecLin ≤ rows p := by
  rintro _ ⟨x,hx,rfl⟩
  let T := Fintype.linearCombination k (fun r => (B r).mulVecLin x)
  have read (u) : (matrix B u).mulVecLin x = T u :=
    (act B u x).trans (Fintype.linearCombination_apply _ _ _).symm
  rw [read]
  rw [Matrix.range_mulVecLin] at ht
  refine Submodule.span_induction (p := fun v _ => T v ∈ rows p) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨l,rfl⟩
    rw [← read]
    exact multiply B p rel l x hx
  · rw [map_zero]; exact (rows p).zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact (rows p).add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact (rows p).smul_mem _ ha

private theorem lose_one [IsAlgClosed k] (good : GenusTwelve.Admissible B)
    (D : Submodule k (Vec k)) (t : Fin 3 → k) (nt : t ≠ 0) :
    finrank k D ≤ finrank k (D.map (matrix B t).mulVecLin) + 1 := by
  have rank : finrank k (LinearMap.range (matrix B t).mulVecLin) = 6 := by
    have e (i) : (B i).map (algebraMap k k) = B i := by ext; simp
    have h := good.2.2 k t nt
    simp only [e] at h
    exact h
  have sum := (matrix B t).mulVecLin.finrank_range_add_finrank_ker
  rw [rank,Module.finrank_fin_fun] at sum
  have low : finrank k (LinearMap.ker (matrix B t).mulVecLin) ≤ 1 := by omega
  have upper := (Submodule.finrank_mono (inf_le_right :
    D ⊓ LinearMap.ker (matrix B t).mulVecLin ≤ LinearMap.ker (matrix B t).mulVecLin)).trans low
  exact (rank_split D (matrix B t).mulVecLin).symm.le.trans (Nat.add_le_add_left upper _)

theorem independent [IsAlgClosed k] (good : GenusTwelve.Admissible B)
    (p : Fin 3 → Vec k) (rel : ∀ i j l, cyclic B p i j l = 0) :
    p = 0 := by
  by_contra np
  obtain ⟨r,nr⟩ := Function.ne_iff.mp np
  obtain ⟨l,nl⟩ := Function.ne_iff.mp nr
  let t₀ := (Matrix.of p).col l
  have nt : t₀ ≠ 0 := fun h => nl (congrFun h r)
  have rt : t₀ ∈ LinearMap.range (Matrix.of p).mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self l)
  have dim : finrank k (rows p) ≤ 3 := by
    have e := (Matrix.of p).rank_le_height
    rw [Matrix.rank_eq_finrank_span_row] at e
    exact e
  have rd : finrank k (rows p) + finrank k (domain p) = 7 := add_dim p
  have low : finrank k (domain p) ≤ finrank k (rows p) + 1 :=
    (lose_one B good (domain p) t₀ nt).trans
      (Nat.add_le_add_right (Submodule.finrank_mono (multiply_range B p rel t₀ rt)) 1)
  have ds : finrank k (rows p) = 3 := by omega
  have dd : finrank k (domain p) = 4 := by omega
  have full : LinearMap.range (Matrix.of p).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact (Matrix.rank_eq_finrank_span_row (Matrix.of p)).trans ds
  have onto (t : Fin 3 → k) (n : t ≠ 0) :
      (domain p).map (matrix B t).mulVecLin = rows p := by
    have inc := multiply_range B p rel t (by rw [full]; trivial)
    apply Submodule.eq_of_le_of_finrank_le inc
    rw [ds]
    exact Nat.le_of_succ_le_succ (dd.ge.trans (lose_one B good (domain p) t n))
  let D : (Fin 4 → k) ≃ₗ[k] domain p := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_fin_fun,dd])
  let S : rows p ≃ₗ[k] (Fin 3 → k) := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_fin_fun,ds])
  obtain ⟨P,hP⟩ := (rows p).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (rows p).subtype_injective)
  let F := S.toLinearMap.comp P
  let I := (domain p).subtype.comp D.toLinearMap
  let H := fun i => F.comp ((B i).mulVecLin.comp I)
  obtain ⟨t,n,bad⟩ := drop H
  apply bad
  intro y
  let u := S.symm y
  have m : u.val ∈ (domain p).map (matrix B t).mulVecLin := by rw [onto t n]; exact u.property
  obtain ⟨x,hx,eq⟩ := m
  let v := D.symm ⟨x,hx⟩
  have read : I v = x := congrArg Subtype.val (D.apply_symm_apply ⟨x,hx⟩)
  have back : P u.val = u := DFunLike.congr_fun hP u
  refine ⟨v,?_⟩
  calc
    _ = F ((matrix B t).mulVecLin (I v)) := by
      rw [act,map_sum]
      simp only [H,Finset.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_smul]
    _ = y := by
      rw [read,eq]
      change S (P u.val) = y
      rw [back]
      exact S.apply_symm_apply y

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Contractions
