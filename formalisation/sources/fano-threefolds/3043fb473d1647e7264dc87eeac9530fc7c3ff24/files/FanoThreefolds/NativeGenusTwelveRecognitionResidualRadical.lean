import FanoThreefolds.NativeGenusBoundDerivativePencil

/-! A pencil of alternating forms on four variables has a singular
member. Its radical controls a common line of residual products. -/

open Module
universe u v w
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Residual
variable {k : Type u} [Field k]
  {E : Type v} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  {K : Type w} [AddCommGroup K] [Module k K] [FiniteDimensional k K]

private theorem find_outside (T D : Submodule k E) (lt : finrank k D < finrank k T) :
    ∃ t ∈ T, t ∉ D := by
  by_contra! h
  have sub : T ≤ D := fun _ h' => h _ h'
  exact lt.not_ge (Submodule.finrank_mono sub)

private theorem singular [IsAlgClosed k] (dim : finrank k E = 4) (rk : finrank k K = 2)
    (q : E →ₗ[k] E →ₗ[k] K) :
    ∃ (l : K →ₗ[k] k) (s : E), Function.Surjective l ∧ s ≠ 0 ∧
      (q.compr₂ l) s = 0 := by
  let e := Module.finBasisOfFinrankEq k K rk
  let a := e.coord 0
  let b := e.coord 1
  let A := q.compr₂ a
  let B := q.compr₂ b
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := k) (by rw [dim]; decide)
  by_cases inj : Function.Injective A
  · have eq : finrank k E = finrank k (E →ₗ[k] k) := by
      rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
    obtain ⟨inverse,hi⟩ := A.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj))
    obtain ⟨r,hr⟩ := Module.End.exists_eigenvalue (inverse.comp B)
    obtain ⟨s,hs⟩ := hr.exists_hasEigenvector
    have right : A (inverse (B s)) = B s := LinearMap.ext_iff.mp hi (B s)
    have scalar : inverse (B s) = r • s := hs.apply_eq_smul
    rw [scalar,map_smul] at right
    refine ⟨b-r • a,s,?_,hs.2,?_⟩
    · intro t
      refine ⟨t • e 1,?_⟩
      simp [a,b,Basis.coord_apply,Finsupp.single_apply]
    · ext t
      change B s t - r • A s t = 0
      exact sub_eq_zero.mpr (LinearMap.congr_fun right.symm t)
  · have bad : ¬∀ s, A s = 0 → s = 0 := fun h =>
      inj (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
    push Not at bad
    obtain ⟨s,hs,ns⟩ := bad
    refine ⟨a,s,?_,ns,hs⟩
    intro t
    exact ⟨t • e 0,by simp [a,Basis.coord_apply,Finsupp.single_apply]⟩

private theorem radical (dim : finrank k E = 4) (A : E →ₗ[k] E →ₗ[k] k)
    (alt : ∀ x, A x x = 0) (skew : ∀ x y, A x y = -A y x)
    (s : E) (ns : s ≠ 0) (hs : A s = 0) :
    2 ≤ finrank k (LinearMap.ker A) := by
  by_contra! low
  obtain ⟨u,hu⟩ : ∃ u, A u ≠ 0 := by
    by_contra! h
    have top := LinearMap.ker_eq_top.mpr (show A = 0 from LinearMap.ext h)
    rw [top,finrank_top,dim] at low
    omega
  obtain ⟨v,hv⟩ : ∃ v, A u v ≠ 0 := by
    by_contra! h
    exact hu (LinearMap.ext h)
  let F := (A u).prod (A v)
  have size := F.finrank_range_add_finrank_ker
  have bound : finrank k (LinearMap.range F) ≤ finrank k (k × k) := Submodule.finrank_le _
  rw [Module.finrank_prod,Module.finrank_self] at bound
  rw [dim] at size
  have pick : finrank k (Submodule.span k {s}) < finrank k (LinearMap.ker F) := by
    rw [finrank_span_singleton ns]
    omega
  obtain ⟨t,ht,outside⟩ := find_outside _ _ pick
  have ut : A u t = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp ht)
  have vt : A v t = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp ht)
  have need : A t ≠ 0 := by
    intro zero
    have eq : Submodule.span k {s} = LinearMap.ker A :=
      Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hs))
        (by rw [finrank_span_singleton ns]; omega)
    exact outside (eq.ge (LinearMap.mem_ker.mpr zero))
  obtain ⟨w,hw⟩ : ∃ w, A t w ≠ 0 := by
    by_contra! h
    exact need (LinearMap.ext h)
  let G := F.prod (A t)
  have tu : A t u = 0 := by rw [skew,ut,neg_zero]
  have tv : A t v = 0 := by rw [skew,vt,neg_zero]
  have onto : Function.Surjective G := by
    rintro ⟨⟨a,b⟩,c⟩
    let d := c / A t w
    refine ⟨d • w + ((a-d*A u w)/A u v) • v + ((d*A v w-b)/A u v) • u,?_⟩
    have vu := skew v u
    apply Prod.ext
    · apply Prod.ext
      · change A u _ = a
        simp only [map_add,map_smul,smul_eq_mul,alt,mul_zero,add_zero,div_mul_cancel₀ _ hv]
        ring
      · change A v _ = b
        simp only [map_add,map_smul,smul_eq_mul,alt,vu,mul_zero,add_zero,mul_neg,div_mul_cancel₀ _ hv]
        ring
    · change A t _ = c
      simp only [map_add,map_smul,smul_eq_mul,tv,tu,mul_zero,add_zero,d,div_mul_cancel₀ _ hw]
  have total := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,dim,Module.finrank_prod,
    Module.finrank_prod,Module.finrank_self] at total
  have sg : G s = 0 := by
    have us : A u s = 0 := by rw [skew,hs,LinearMap.zero_apply,neg_zero]
    have vs : A v s = 0 := by rw [skew,hs,LinearMap.zero_apply,neg_zero]
    have ts : A t s = 0 := by rw [skew,hs,LinearMap.zero_apply,neg_zero]
    exact Prod.ext (Prod.ext us vs) ts
  have tg : G t = 0 := Prod.ext (LinearMap.mem_ker.mp ht) (alt t)
  have eq : Submodule.span k {s} = LinearMap.ker G :=
    Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr sg))
      (by rw [finrank_span_singleton ns]; omega)
  exact outside (eq.ge (LinearMap.mem_ker.mpr tg))

private theorem witness_zero (dim : finrank k E = 4) (q : E →ₗ[k] E →ₗ[k] K)
    (alt : ∀ x, q x x = 0) (skew : ∀ x y, q x y = -q y x)
    (iso : ∀ T : Submodule k E, 3 ≤ finrank k T → ∃ u ∈ T, ∃ v ∈ T, q u v ≠ 0)
    (L : Submodule k K) (small : finrank k L = 1) (S : Submodule k E)
    (large : 2 ≤ finrank k S) (rad : ∀ s ∈ S, ∀ t, q s t ∈ L)
    (zero : ∀ s ∈ S, ∀ t ∈ S, q s t = 0)
    (x : E) (hx : x ∈ S) :
    ∃ y z, q x y = 0 ∧ q x z = 0 ∧ q y z ≠ 0 ∧ q y z ∈ L := by
  have lt : finrank k S < 3 := by
    by_contra! high
    obtain ⟨u,hu,v,hv,n⟩ := iso S high
    exact n (zero _ hu _ hv)
  have rank := (q x).finrank_range_add_finrank_ker
  have le : LinearMap.range (q x) ≤ L := by
    rintro _ ⟨z,rfl⟩
    exact rad x hx z
  have b := Submodule.finrank_mono le
  rw [small] at b
  rw [dim] at rank
  obtain ⟨t,ht,nt⟩ := find_outside (LinearMap.ker (q x)) S (by omega)
  let T := S ⊔ Submodule.span k {t}
  have strict : S < T := lt_of_le_of_ne le_sup_left (fun e => nt (e.ge
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton t)))))
  have high := Submodule.finrank_lt_finrank_of_lt strict
  have inc : T ≤ LinearMap.ker (q x) := sup_le
    (fun s hs => LinearMap.mem_ker.mpr (zero x hx s hs))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)
  obtain ⟨y,hy,z,hz,n⟩ := iso T (by omega)
  refine ⟨y,z,LinearMap.mem_ker.mp (inc hy),LinearMap.mem_ker.mp (inc hz),n,?_⟩
  obtain ⟨s,hs,a,ha,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r,hr,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have tr : q t r ∈ L := by rw [skew]; exact L.neg_mem (rad r hr t)
  rw [map_add q,LinearMap.add_apply,map_smul q,LinearMap.smul_apply]
  refine L.add_mem (rad s hs _) (L.smul_mem c ?_)
  rw [map_add,map_smul,alt,smul_zero,add_zero]
  exact tr

theorem common_line [IsAlgClosed k] (dim : finrank k E = 4) (rk : finrank k K = 2)
    (q : E →ₗ[k] E →ₗ[k] K) (alt : ∀ x, q x x = 0) (skew : ∀ x y, q x y = -q y x)
    (iso : ∀ T : Submodule k E, 3 ≤ finrank k T → ∃ u ∈ T, ∃ v ∈ T, q u v ≠ 0) :
    ∃ L : Submodule k K, finrank k L = 1 ∧ ∃ D : Submodule k E, 2 ≤ finrank k D ∧
      ∀ x ∈ D, ∃ y z, q x y = 0 ∧ q x z = 0 ∧ q y z ≠ 0 ∧ q y z ∈ L := by
  obtain ⟨l,s,onto,ns,hs⟩ := singular dim rk q
  let A := q.compr₂ l
  let L := LinearMap.ker l
  let S := LinearMap.ker A
  have line : finrank k L = 1 := by
    have size := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_self,rk] at size
    change 1 + finrank k L = 2 at size
    omega
  have high : 2 ≤ finrank k S :=
    radical dim A (fun x => (congrArg l (alt x)).trans (map_zero _))
      (fun x y => (congrArg l (skew x y)).trans (map_neg _ _)) s ns hs
  have rad (x : E) (hx : x ∈ S) (y : E) : q x y ∈ L :=
    LinearMap.mem_ker.mpr (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y)
  refine ⟨L,line,?_⟩
  by_cases h : ∀ x ∈ S, ∀ y ∈ S, q x y = 0
  · exact ⟨S,high,witness_zero dim q alt skew iso L line S high rad h⟩
  push Not at h
  obtain ⟨u,hu,v,hv,n⟩ := h
  let F := ((q u).codRestrict L (rad u hu)).prod ((q v).codRestrict L (rad v hv))
  have size := F.finrank_range_add_finrank_ker
  have low : finrank k (LinearMap.range F) ≤ finrank k (L × L) := Submodule.finrank_le _
  rw [Module.finrank_prod,line] at low
  rw [dim] at size
  refine ⟨LinearMap.ker F,by omega,?_⟩
  intro x hx
  have eq := LinearMap.mem_ker.mp hx
  have ux : q u x = 0 := congrArg Subtype.val (congrArg Prod.fst eq)
  have vx : q v x = 0 := congrArg Subtype.val (congrArg Prod.snd eq)
  exact ⟨u,v,by rw [skew,ux,neg_zero],by rw [skew,vx,neg_zero],n,rad _ hu v⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition.Residual
