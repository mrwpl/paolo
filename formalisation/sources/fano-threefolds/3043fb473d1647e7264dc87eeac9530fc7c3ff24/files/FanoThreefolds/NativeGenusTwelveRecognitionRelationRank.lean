import FanoThreefolds.NativeGenusTwelveRecognitionIndependentContractions
import FanoThreefolds.NativeGenusTwelveConstructionContraction
import FanoThreefolds.PanelBLinearSubstitution

/-! Ordered-coordinate linear relations. The adjacent transpositions
leave at most thirty-five independent classes. Testing on coordinate
frames detects the twenty-one contraction classes in that quotient. -/

open AlgebraicGeometry Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
open GenusTwelve (Column orderedDimension contraction)
open PanelB.LinearSection
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

abbrev Ambient (k : Type u) [Field k] := One k orderedDimension

def first (q : Column) := (Equiv.swap (0 : Fin 3) 1).toEmbedding.trans q
def last (q : Column) := (Equiv.swap (1 : Fin 3) 2).toEmbedding.trans q

def swaps (k : Type u) [Field k] : Submodule k (Ambient k) :=
  Submodule.span k (Set.range (fun q : Column => orderedVariable k q + orderedVariable k (first q)) ∪
    Set.range (fun q : Column => orderedVariable k q + orderedVariable k (last q)))

def equation (B : GenusTwelve.Net k) (p : Fin 3 × Fin 7) := contraction (B p.1) p.2

theorem relations_eq (B : GenusTwelve.Net k) :
    linearRelations B = swaps k ⊔ Submodule.span k (Set.range (equation B)) :=
  Submodule.span_union _ _

theorem card_variables : orderedDimension + 1 = 210 := by
  have e := Fintype.card_congr (Grassmannian.pluckerIndexEquiv 4 7)
  rw [Fintype.card_fin,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at e
  exact e.symm.trans (by decide)

theorem ambient_rank (k : Type u) [Field k] : finrank k (Ambient k) = 210 :=
  (finrank_eq_card_basis (variableBasis k orderedDimension)).trans
    ((Fintype.card_fin _).trans card_variables)

def evaluate (k : Type u) [Field k] [Algebra k R] (M : GenusTwelve.Frame R) :
    Ambient k →ₗ[k] R :=
  (MvPolynomial.aeval (R := k) (fun i =>
    Grassmannian.plucker M ((Grassmannian.pluckerIndexEquiv 4 7).symm i))).toLinearMap.comp
      (polyGrading k orderedDimension 1).subtype

theorem evaluate_var (M : GenusTwelve.Frame R) (q : Column) :
    evaluate k M (orderedVariable k q) = Grassmannian.plucker M q := by
  change MvPolynomial.aeval (R := k) (fun i =>
    Grassmannian.plucker M ((Grassmannian.pluckerIndexEquiv 4 7).symm i))
    (MvPolynomial.X (Grassmannian.pluckerIndexEquiv 4 7 q)) = _
  rw [MvPolynomial.aeval_X]
  simp

theorem evaluate_contraction (M : GenusTwelve.Frame R) (A : GenusTwelve.Form k) (c : Fin 7) :
    evaluate k M (contraction A c) =
      GenusTwelve.contractedMinor (A.map (algebraMap k R)) M c := by
  unfold contraction GenusTwelve.contractedMinor
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : q 0 < q 1 ∧ q 2 = c
  · rw [if_pos h,if_pos h,map_smul,Matrix.map_apply,← Algebra.smul_def]
    exact congrArg (fun y => A (q 0) (q 1) • y) (evaluate_var (k := k) M q)
  · simp only [if_neg h,map_zero]

theorem evaluate_swaps (M : GenusTwelve.Frame R) :
    swaps k ≤ LinearMap.ker (evaluate k M) := by
  apply Submodule.span_le.mpr
  rintro _ (⟨q,rfl⟩|⟨q,rfl⟩) <;>
    apply LinearMap.mem_ker.mpr <;>
    simp only [map_add,evaluate_var,← GenusTwelve.minorAt_column] <;>
    simp [first,last,Equiv.swap_apply_def,GenusTwelve.minorAt,Matrix.det_fin_three,
      Matrix.submatrix_apply] <;> norm_num <;> ring

private def half (A : GenusTwelve.Form k) (i j : Fin 7) : k :=
  ∑ p : Fin 7 × Fin 7, if p.1 < p.2 then A p.1 p.2 *
    ((Pi.single i 1 : Fin 7 → k) p.1 * (Pi.single j 1 : Fin 7 → k) p.2) else 0

private theorem half_eq (A : GenusTwelve.Form k) (i j : Fin 7) :
    half A i j = if i < j then A i j else 0 := by
  unfold half
  rw [Finset.sum_eq_single (i,j)]
  · simp
  · rintro ⟨a,b⟩ _ ne
    by_cases h : a = i
    · have nb : b ≠ j := by intro e; exact ne (Prod.ext h e)
      simp [Pi.single_apply,nb,Ne.symm nb]
    · simp [Pi.single_apply,h,Ne.symm h]
  · simp

private theorem on_frame (A : GenusTwelve.Form k) (diag : ∀ i, A i i = 0)
    (skew : ∀ i j, A i j = -A j i) (M : GenusTwelve.Frame k)
    (i j : Fin 7) (x y : Fin 3) (a : M x = Pi.single i 1) (b : M y = Pi.single j 1) :
    GenusTwelve.rowPair A M x y = A i j := by
  have eq : GenusTwelve.rowPair A M x y = half A i j - half A j i := by
    unfold GenusTwelve.rowPair half
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [a,b]
    split <;> ring
  rw [eq,half_eq,half_eq]
  rcases lt_trichotomy i j with l|e|l
  · simp [l,not_lt.mpr l.le]
  · subst j
    simp [diag]
  · simp only [l,not_lt.mpr l.le,if_false,if_true,zero_sub]
    exact (skew i j).symm

private theorem test (B : GenusTwelve.Net k) (good : GenusTwelve.Admissible B)
    (p : Fin 3 → Fin 7 → k) (i j l : Fin 7)
    (h : ∑ r, ∑ c, p r c • contraction (B r) c ∈ swaps k) :
    Contractions.cyclic B p i j l = 0 := by
  let M : GenusTwelve.Frame k := Matrix.of ![Pi.single i 1,Pi.single j 1,Pi.single l 1]
  have zero := LinearMap.mem_ker.mp (evaluate_swaps M h)
  simp only [map_sum,map_smul,evaluate_contraction,smul_eq_mul] at zero
  unfold Contractions.cyclic
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) zero
  have same : (B r).map (algebraMap k k) = B r := by ext; simp
  have a : M 0 = Pi.single i 1 := rfl
  have b : M 1 = Pi.single j 1 := rfl
  have d : M 2 = Pi.single l 1 := rfl
  have pair := on_frame (B r) (good.1 r) (good.2.1 r) M
  simp only [same,GenusTwelve.contractedMinor_eq,pair _ _ _ _ a b,pair _ _ _ _ a d,
    pair _ _ _ _ b d,a,b,d,Pi.single_apply,mul_ite,mul_zero,mul_one,mul_sub,mul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  rw [good.2.1 r l i]
  ring

theorem independent [IsAlgClosed k] (B : GenusTwelve.Net k) (good : GenusTwelve.Admissible B) :
    LinearIndependent k (fun p => (swaps k).mkQ (equation B p)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let p := Function.curry c
  have h : ∑ r, ∑ j, p r j • contraction (B r) j ∈ swaps k := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (swaps k).mkQ _ = 0
    rw [Fintype.sum_prod_type] at hc
    simpa only [p,Function.curry,equation,map_sum,map_smul] using hc
  have e : p = 0 := Contractions.independent B good p (fun i j l => test B good p i j l h)
  rintro ⟨i,j⟩
  exact congrFun (congrFun e i) j

private abbrev Triple := {t : Fin 7 × Fin 7 × Fin 7 // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

set_option maxHeartbeats 600000 in
private theorem triples : Fintype.card Triple = 35 := by
  rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ] <;> decide

private def sorted (t : Triple) : Column :=
  ⟨![t.val.1,t.val.2.1,t.val.2.2],by
    obtain ⟨⟨a,b,c⟩,ab,bc⟩ := t
    intro i j h
    have ac := lt_trans ab bc
    fin_cases i <;> fin_cases j <;> simp [ab.ne,bc.ne,ac.ne,ab.ne',bc.ne',ac.ne'] at h ⊢⟩

theorem ordered_span (k : Type u) [Field k] :
    Submodule.span k (Set.range (orderedVariable k)) = ⊤ := by
  apply top_unique
  rw [← (variableBasis k orderedDimension).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨q,rfl⟩ := (Grassmannian.pluckerIndexEquiv 4 7).surjective i
  rw [variableBasis_apply]
  exact Submodule.subset_span (Set.mem_range_self q)

private theorem sort (k : Type u) [Field k] (T : Submodule k (Ambient k))
    (inc : swaps k ≤ T) (base : ∀ t, orderedVariable k (sorted t) ∈ T) (q : Column) :
    orderedVariable k q ∈ T := by
  have step₁ (x : Column) (h : orderedVariable k (first x) ∈ T) :
      orderedVariable k x ∈ T := by
    have e : orderedVariable k x + orderedVariable k (first x) ∈ swaps k :=
      Submodule.subset_span (Or.inl ⟨x,rfl⟩)
    exact (T.add_mem_iff_left h).mp (inc e)
  have step₂ (x : Column) (h : orderedVariable k (last x) ∈ T) :
      orderedVariable k x ∈ T := by
    have e : orderedVariable k x + orderedVariable k (last x) ∈ swaps k :=
      Submodule.subset_span (Or.inr ⟨x,rfl⟩)
    exact (T.add_mem_iff_left h).mp (inc e)
  have done (x : Column) (ab : x 0 < x 1) (bc : x 1 < x 2) :
      orderedVariable k x ∈ T := by
    let t : Triple := ⟨(x 0,x 1,x 2),ab,bc⟩
    have e : sorted t = x := by
      apply Function.Embedding.ext
      intro i
      fin_cases i <;> rfl
    rw [← e]
    exact base t
  have n₁ : q 0 ≠ q 1 := q.injective.ne (by decide)
  have n₂ : q 1 ≠ q 2 := q.injective.ne (by decide)
  have n₃ : q 0 ≠ q 2 := q.injective.ne (by decide)
  rcases lt_or_gt_of_ne n₁ with ab|ba
  · rcases lt_or_gt_of_ne n₂ with bc|cb
    · exact done q ab bc
    rcases lt_or_gt_of_ne n₃ with ac|ca
    · exact step₂ q (done _ ac cb)
    · exact step₂ q (step₁ _ (done _ ca ab))
  · rcases lt_or_gt_of_ne n₃ with ac|ca
    · exact step₁ q (done _ ba ac)
    rcases lt_or_gt_of_ne n₂ with bc|cb
    · exact step₁ q (step₂ _ (done _ bc ca))
    · exact step₁ q (step₂ _ (step₁ _ (done _ cb ba)))

theorem swaps_lower (k : Type u) [Field k] : 175 ≤ finrank k (swaps k) := by
  letI : Module.Finite k (Ambient k) := Module.Finite.of_basis (variableBasis k orderedDimension)
  let f := orderedVariable k ∘ sorted
  let T := Submodule.span k (Set.range f)
  have full : swaps k ⊔ T = ⊤ := by
    apply top_unique
    rw [← ordered_span k]
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    exact sort k _ le_sup_left
      (fun t => (le_sup_right : T ≤ swaps k ⊔ T) (Submodule.subset_span (Set.mem_range_self t))) q
  have low : finrank k T ≤ 35 := (finrank_range_le_card (R := k) f).trans triples.le
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (swaps k) T
  rw [full,finrank_top,ambient_rank] at sum
  have bound : 210 ≤ finrank k (swaps k) + 35 :=
    (Nat.le_add_right _ _).trans (sum.le.trans (Nat.add_le_add_left low _))
  omega

private theorem split_map {E F : Type*} [AddCommGroup E] [Module k E]
    [AddCommGroup F] [Module k F] (U : Submodule k E) [FiniteDimensional k U]
    (g : E →ₗ[k] F) :
    finrank k (U.map g) + finrank k (U ⊓ LinearMap.ker g : Submodule k E) =
      finrank k U := by
  have e := (g.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq U,
    LinearMap.ker_domRestrict,Submodule.map_comap_subtype] at e
  exact e

theorem relations_lower [IsAlgClosed k] (B : GenusTwelve.Net k) (good : GenusTwelve.Admissible B) :
    196 ≤ finrank k (linearRelations B) := by
  letI : Module.Finite k (Ambient k) := Module.Finite.of_basis (variableBasis k orderedDimension)
  let S := swaps k
  let T := linearRelations B
  have inc : S ≤ T := by rw [show T = linearRelations B from rfl,relations_eq]; exact le_sup_left
  have sum := split_map (k := k) (E := Ambient k) (F := Ambient k ⧸ S) T S.mkQ
  rw [S.ker_mkQ,inf_eq_right.mpr inc] at sum
  let e := fun p => S.mkQ (equation B p)
  have le : Submodule.span k (Set.range e) ≤ T.map S.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    refine ⟨equation B p,?_,rfl⟩
    change equation B p ∈ linearRelations B
    rw [relations_eq]
    exact (le_sup_right : Submodule.span k (Set.range (equation B)) ≤ _) <|
      Submodule.subset_span (Set.mem_range_self p)
  have ind : LinearIndependent k e := independent B good
  have rk : finrank k (Submodule.span k (Set.range e)) = 21 := by
    rw [finrank_span_eq_card ind,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have low : 21 ≤ finrank k (T.map S.mkQ) := rk.ge.trans (Submodule.finrank_mono le)
  exact (show 196 = 21+175 from rfl).le.trans ((Nat.add_le_add low (swaps_lower k)).trans sum.le)

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
