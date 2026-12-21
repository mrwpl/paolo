import FanoThreefolds.NativeGenusTwelveExistenceMinors
import FanoThreefolds.NativeGenusTwelveExistenceAvoidance

/-! A rank-six certificate for alternating forms in seven variables.
Two pivot eliminations and a surviving coefficient give a homogeneous
test which remains valid after extension of the original field. -/

open AlgebraicGeometry Module MvPolynomial
open FanoThreefolds.PanelB (projectiveAvoidanceOpen mem_projectiveAvoidanceOpen_iff)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Elimination
open GenusTwelve GenusTwelve.Existence
noncomputable section

variable {R : Type u} [CommRing R] {k : Type v} [Field k]

def alternating (M : Form R) : Prop :=
  (∀ i, M i i = 0) ∧ ∀ i j, M i j = -M j i

def cut (M : Form R) (i j : Fin 7) : Form R :=
  Matrix.of fun a b => M i j * M a b - (M a i * M b j - M a j * M b i)

theorem cut_alt {M : Form R} (h : alternating M) (i j : Fin 7) :
    alternating (cut M i j) := by
  constructor
  · intro l
    simp [cut,h.1,mul_comm]
  · intro a b
    simp only [cut,Matrix.of_apply]
    rw [h.2 a b]
    ring

theorem cut_left {M : Form R} (h : alternating M) (i j t : Fin 7) :
    cut M i j i t = 0 := by
  simp only [cut,Matrix.of_apply,h.1]
  rw [h.2 t i]
  ring

theorem cut_right {M : Form R} (h : alternating M) (i j t : Fin 7) :
    cut M i j j t = 0 := by
  simp only [cut,Matrix.of_apply,h.1]
  rw [h.2 j i,h.2 t j]
  ring

theorem select_pair {M : Form R} (h : M ≠ 0) : ∃ i j, M i j ≠ 0 := by
  by_contra! h'
  exact h (Matrix.ext h')

theorem rank_drop {M : Form k} (h : alternating M) (i j : Fin 7) (n : M i j ≠ 0) :
    (cut M i j).rank + 2 ≤ M.rank := by
  let V := Submodule.span k (Set.range M.col)
  let L : (Fin 7 → k) →ₗ[k] k × k := (LinearMap.proj i).prod (LinearMap.proj j)
  have col (i) : M.col i ∈ V := Submodule.subset_span (Set.mem_range_self _)
  have onto : V.map L = ⊤ := by
    refine top_unique ?_
    rintro ⟨a,b⟩ _
    refine ⟨(a / M i j) • M.col j - (b / M i j) • M.col i,
      V.sub_mem (V.smul_mem _ (col _)) (V.smul_mem _ (col _)),?_⟩
    have e := h.2 j i
    apply Prod.ext <;>
      simp [L,Matrix.col_apply,h.1,e,div_mul_cancel₀ _ n]
  have sub : Submodule.span k (Set.range (cut M i j).col) ≤ V ⊓ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    have eq : (cut M i j).col t =
        M i j • M.col t - (M t j • M.col i - M t i • M.col j) := by
      funext a
      simp only [cut,Matrix.col_apply,Matrix.of_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    refine ⟨?_,LinearMap.mem_ker.mpr (Prod.ext (cut_left h i j t) (cut_right h i j t))⟩
    rw [eq]
    exact V.sub_mem (V.smul_mem _ (col t))
      (V.sub_mem (V.smul_mem _ (col i)) (V.smul_mem _ (col j)))
  have split := (L.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq V,
    LinearMap.ker_domRestrict,Submodule.map_comap_subtype,onto,finrank_top,
    Module.finrank_prod,Module.finrank_self] at split
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,add_comm]
  exact le_trans (Nat.add_le_add_left (Submodule.finrank_mono sub) 2) split.le

abbrev Test := Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7

def certificate (M : Form R) : Test → R
  | (i,j,a,b,c,d) => M i j * cut M i j a b * cut (cut M i j) a b c d

theorem six_lower {M : Form k} (h : alternating M) (t : Test) (n : certificate M t ≠ 0) :
    6 ≤ M.rank := by
  rcases t with ⟨i,j,a,b,c,d⟩
  change M i j * cut M i j a b * cut (cut M i j) a b c d ≠ 0 at n
  have p := left_ne_zero_of_mul n
  have r := rank_drop h i j (left_ne_zero_of_mul p)
  have s := rank_drop (cut_alt h i j) a b (right_ne_zero_of_mul p)
  have t := rank_drop (cut_alt (cut_alt h i j) a b) c d (right_ne_zero_of_mul n)
  omega

theorem six_exact [CharZero k] {M : Form k} (h : alternating M)
    (t : Test) (n : certificate M t ≠ 0) : M.rank = 6 := by
  have lower := six_lower h t n
  have sk : M.transpose = -M := Matrix.ext fun i j => h.2 j i
  have twice := (Matrix.det_transpose M).symm.trans
    ((congrArg Matrix.det sk).trans (Matrix.det_neg M))
  have odd : Odd (Fintype.card (Fin 7)) := by rw [Fintype.card_fin]; exact ⟨3,rfl⟩
  rw [odd.neg_one_pow,neg_one_mul] at twice
  have zero : M.det = 0 := by
    have e : (2 : k)*M.det = 0 := (two_mul _).trans (eq_neg_iff_add_eq_zero.mp twice)
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero
  have upper := M.rank_le_width
  have excl : M.rank ≠ 7 := by
    intro full
    have sur : Function.Surjective M.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (full.trans (Fintype.card_fin 7).symm)
    exact ((M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp sur)).ne_zero zero)
  omega

private theorem homogeneous_cut (M : Form (MvPolynomial (Fin 3) k)) (n : ℕ)
    (h : ∀ i j, (M i j).IsHomogeneous n) (i j a b : Fin 7) :
    (cut M i j a b).IsHomogeneous (n+n) :=
  ((h i j).mul (h a b)).sub (((h a i).mul (h b j)).sub ((h a j).mul (h b i)))

theorem homogeneous_test (B : Net k) (t : Test) :
    ∃ d, (certificate (linearMatrix B) t).IsHomogeneous d := by
  rcases t with ⟨i,j,a,b,c,d⟩
  have one (u v) : (linearMatrix B u v).IsHomogeneous 1 := by
    simp only [linearMatrix,Matrix.of_apply]
    exact IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
  have two := homogeneous_cut _ 1 one i j
  have four := homogeneous_cut _ 2 two a b
  exact ⟨7,((one i j).mul (two a b)).mul (four c d)⟩

private theorem cut_map {S : Type*} [CommRing S] (φ : R →+* S) (M : Form R) (N : Form S)
    (e : ∀ i j, φ (M i j) = N i j) (i j a b : Fin 7) :
    φ (cut M i j a b) = cut N i j a b := by
  simp only [cut,Matrix.of_apply,map_mul,map_sub,e]

theorem evaluate_test {K : Type*} [Field K] (B : Net k) (φ : k →+* K)
    (t : Fin 3 → K) (m : Test) :
    eval t (MvPolynomial.map φ (certificate (linearMatrix B) m)) =
      certificate (combine (mapNet φ B) t) m := by
  let ev := (eval t).comp (MvPolynomial.map φ)
  have entries (i j) : ev (linearMatrix B i j) = combine (mapNet φ B) t i j := by
    simp only [ev,RingHom.comp_apply,linearMatrix,Matrix.of_apply,combine,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,mapNet,Matrix.map_apply,map_sum,map_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [mul_comm]
  rcases m with ⟨i,j,a,b,c,d⟩
  change ev (linearMatrix B i j * cut (linearMatrix B) i j a b *
    cut (cut (linearMatrix B) i j) a b c d) = _
  rw [map_mul,map_mul,entries,cut_map _ _ _ entries,
    cut_map _ _ _ (cut_map _ _ _ entries i j)] <;> rfl

theorem admissible {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    (B : Net k) (diag : ∀ t i, B t i i = 0) (skew : ∀ t i j, B t i j = -B t j i)
    (test : ∀ t : Fin 3 → k, t ≠ 0 → ∃ m, certificate (combine B t) m ≠ 0) :
    GenusTwelve.Admissible B := by
  let G := fun m => certificate (linearMatrix B) m
  have good : Spec.map (CommRingCat.ofHom (RingHom.id k)) (IsLocalRing.closedPoint k) ∈
      projectiveAvoidanceOpen (n := 2) G := by
    rw [coeff_prime (RingHom.id k) (RingHom.id k),RingHom.id_comp]
    refine (mem_projectiveAvoidanceOpen_iff (n := 2) G (homogeneous_test B)
      (RingHom.id k) (RingHom.id k) (fun _ => rfl)).mpr ?_
    intro t ht
    by_contra nt
    obtain ⟨m,nm⟩ := test t nt
    have h := ht m
    unfold G at h
    rw [evaluate_test] at h
    exact nm h
  refine ⟨diag,skew,?_⟩
  intro K _ _ _ a na
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let ψ := algebraMap k K
  let M := combine (mapNet ψ B) a
  have alt : alternating M := by
    refine ⟨fun i => ?_,fun i j => ?_⟩
    · simp [M,combine,mapNet,Matrix.sum_apply,diag]
    · exact congrArg (fun A : Form K => A j i) (combine_skew B skew ψ a)
  have possible : ∃ m, certificate M m ≠ 0 := by
    by_contra! miss
    apply na
    apply no_geometric_zero G (homogeneous_test B) (RingHom.id k) ψ good a
    intro m
    unfold G
    rw [evaluate_test,RingHom.comp_id]
    exact miss m
  obtain ⟨m,hm⟩ := possible
  exact six_exact alt m hm

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Elimination
