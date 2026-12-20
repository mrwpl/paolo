import FanoThreefolds.NativeGenusTwelveRecognitionJetCalculus

/-! The growth of four quadrics on the plane.
Multiplication by one linear form reaches both missing dimensions.
The square of that form then reaches the entire quartic quotient. -/

open Module MvPolynomial
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Quadrics

variable {k : Type u} [Field k] {W : Submodule k (PlaneRing k)}

private theorem image_rank {R : Type v} [AddCommGroup R] [Module k R]
    (G : PlaneRing k →ₗ[k] R) {p : R} (np : p ≠ 0)
    (low : finrank k ((Forms k 1).map G) ≤ 1) (mem : p ∈ (Forms k 1).map G) :
    ∀ x ∈ Forms k 1, G x ∈ Submodule.span k {p} := by
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem p _).mpr mem)
    (low.trans (finrank_span_singleton np).ge)
  exact fun x hx => eq.ge ⟨x,hx,rfl⟩

private theorem next_pair {R : Type v} [AddCommGroup R] [Module k R]
    (F : PlaneRing k →ₗ[k] R) {T : Submodule k R}
    (no : ¬ (Forms k 2).map F ≤ T) :
    ∃ a ∈ Forms k 1, ∃ b ∈ Forms k 1, F (a*b) ∉ T := by
  by_contra! h
  apply no
  exact Submodule.map_le_iff_le_comap.mpr ((forms_product 1 1).ge.trans
    (Submodule.mul_le.mpr (fun x hx y hy => h x hx y hy)))

/-- The rank-two quotient of the space of quadrics can be reached by
products with one fixed linear factor. -/
theorem one_factor {R : Type v} [AddCommGroup R] [Module k R]
    (F : PlaneRing k →ₗ[k] R) (dim : finrank k ((Forms k 2).map F) = 2) :
    ∃ a ∈ Forms k 1, (Forms k 1).map (F.comp (LinearMap.mulLeft k a)) =
      (Forms k 2).map F := by
  let L (a : PlaneRing k) := F.comp (LinearMap.mulLeft k a)
  have le (a : PlaneRing k) (ha : a ∈ Forms k 1) :
      (Forms k 1).map (L a) ≤ (Forms k 2).map F := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,forms_mul ha hx,rfl⟩
  by_contra! bad
  have low (a : PlaneRing k) (ha : a ∈ Forms k 1) : finrank k ((Forms k 1).map (L a)) ≤ 1 := by
    by_contra! h
    exact bad a ha (Submodule.eq_of_le_of_finrank_le (le a ha) (dim.le.trans (show 2 ≤ _ from h)))
  have pos : ¬ (Forms k 2).map F ≤ ⊥ := by
    intro inc
    have := eq_bot_iff.mpr inc
    rw [this,finrank_bot] at dim
    contradiction
  obtain ⟨a,ha,b,hb,n⟩ := next_pair F pos
  have nz : F (a*b) ≠ 0 := fun h => n ((Submodule.mem_bot k).mpr h)
  let T := Submodule.span k {F (a*b)}
  have out : ¬ (Forms k 2).map F ≤ T := by
    intro h
    have q := Submodule.finrank_mono h
    rw [dim,show finrank k T = 1 from finrank_span_singleton nz] at q
    contradiction
  obtain ⟨c,hc,d,hd,no⟩ := next_pair F out
  have m (x y : PlaneRing k) (hx : x ∈ Forms k 1) (hy : y ∈ Forms k 1)
      (e : F (x*y) = F (a*b)) (z : PlaneRing k) (hz : z ∈ Forms k 1) :
      F (x*z) ∈ T :=
    image_rank (L x) nz (low x hx) ⟨y,hy,e⟩ z hz
  have bc := m b a hb ha (by rw [mul_comm b]) c hc
  rw [mul_comm b c] at bc
  obtain ⟨r,er⟩ := Submodule.mem_span_singleton.mp bc
  let u := a + (c - r • a)
  have hu : u ∈ Forms k 1 := Submodule.add_mem _ ha
    (Submodule.sub_mem _ hc (Submodule.smul_mem _ _ ha))
  have eb : F (u*b) = F (a*b) := by
    unfold u
    rw [add_mul,sub_mul,smul_mul_assoc,map_add,map_sub,map_smul,er,sub_self,add_zero]
  have ud := m u b hu hb eb d hd
  have ad := m a b ha hb rfl d hd
  have hit := T.add_mem (T.sub_mem ud ad) (T.smul_mem r ad)
  unfold u at hit
  rw [add_mul,sub_mul,smul_mul_assoc,map_add,map_sub,map_smul,add_sub_cancel_left,
    sub_add_cancel] at hit
  exact no hit

private theorem quotient_rank (le : W ≤ Forms k 2) (dim : finrank k W = 4) :
    finrank k ((Forms k 2).map W.mkQ) = 2 := by
  have r := rank_split (Forms k 2) W.mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr le,forms_rank_two,dim] at r
  omega

private theorem multiply_twice {a : PlaneRing k} (ha : a ∈ Forms k 1)
    (hit : (Forms k 1).map (W.mkQ.comp (LinearMap.mulLeft k a)) =
      (Forms k 2).map W.mkQ) :
    let Y := Forms k 2 * W
    let G := Y.mkQ.comp (LinearMap.mulLeft k (a*a))
    (Forms k 4).map Y.mkQ = (Forms k 2).map G := by
  let Y := Forms k 2 * W
  let G := Y.mkQ.comp (LinearMap.mulLeft k (a*a))
  change (Forms k 4).map Y.mkQ = (Forms k 2).map G
  have lift (u) (hu : u ∈ Forms k 2) : ∃ t ∈ Forms k 1, u - a*t ∈ W := by
    obtain ⟨t,ht,eq⟩ := hit.ge (show W.mkQ u ∈ (Forms k 2).map W.mkQ from ⟨u,hu,rfl⟩)
    exact ⟨t,ht,(Submodule.Quotient.eq W).mp eq.symm⟩
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine (forms_product 2 2).ge.trans (Submodule.mul_le.mpr ?_)
    intro x hx y hy
    obtain ⟨r,hr,er⟩ := lift x hx
    obtain ⟨t,ht,et⟩ := lift y hy
    refine ⟨r*t,forms_mul hr ht,?_⟩
    change Y.mkQ (a*a*(r*t)) = Y.mkQ (x*y)
    apply (Submodule.Quotient.eq Y).mpr
    have mem := Y.add_mem (Submodule.mul_mem_mul hy er)
      (Submodule.mul_mem_mul (forms_mul ha hr) et)
    rw [show a*a*(r*t)-x*y = -(y*(x-a*r)+a*r*(y-a*t)) by ring]
    exact Y.neg_mem mem
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,forms_mul (forms_mul ha ha) hv,rfl⟩

/-- At the minimum, an entire net of multiples of a linear form
must already lie in the given four-plane. -/
theorem quartic_growth (le : W ≤ Forms k 2) (dim : finrank k W = 4) :
    13 ≤ finrank k (Forms k 2 * W : Submodule k (PlaneRing k)) ∧
    (finrank k (Forms k 2 * W : Submodule k (PlaneRing k)) ≤ 13 →
      ∃ x ∈ Forms k 1, x ≠ 0 ∧ ∀ t ∈ Forms k 1, x*t ∈ W) := by
  have pair := quotient_rank le dim
  obtain ⟨a,ha,hit⟩ := one_factor W.mkQ pair
  let Y := Forms k 2 * W
  let G := Y.mkQ.comp (LinearMap.mulLeft k (a*a))
  let D := Forms k 2 ⊓ LinearMap.ker G
  have inc : W ≤ D := by
    intro w hw
    refine ⟨le hw,LinearMap.mem_ker.mpr ?_⟩
    exact (Submodule.Quotient.mk_eq_zero Y).mpr (Submodule.mul_mem_mul (forms_mul ha ha) hw)
  have leY : Y ≤ Forms k 4 := (mul_le_mul' le_rfl le).trans (forms_product 2 2).le
  letI : FiniteDimensional k D := Submodule.finiteDimensional_of_le
    (show D ≤ Forms k 2 from inf_le_left)
  have near : 4 ≤ finrank k D := dim.ge.trans (Submodule.finrank_mono inc)
  have eq : (Forms k 4).map Y.mkQ = (Forms k 2).map G := multiply_twice ha hit
  have size : finrank k (Forms k 4) = 15 := by
    rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have r := rank_split (Forms k 4) Y.mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr leY,eq,size] at r
  have s := rank_split (Forms k 2) G
  change finrank k ((Forms k 2).map G) + finrank k D = _ at s
  rw [forms_rank_two] at s
  change 13 ≤ finrank k Y ∧ (finrank k Y ≤ 13 → _)
  have estimate (x y d : ℕ) (h : x+y = 15) (i : x+d = 6) (j : 4 ≤ d) :
      13 ≤ y ∧ (y ≤ 13 → d ≤ 4) := by omega
  have both := estimate (finrank k ((Forms k 2).map G)) (finrank k Y) (finrank k D) r s near
  refine ⟨both.1,fun small => ?_⟩
  have low : finrank k D ≤ 4 := both.2 small
  have exactD : W = D := Submodule.eq_of_le_of_finrank_le inc (low.trans dim.ge)
  let L := W.mkQ.comp (LinearMap.mulLeft k a)
  have h := rank_split (Forms k 1) L
  have one : finrank k (Forms k 1) = 3 := by
    rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  rw [show (Forms k 1).map L = _ from hit,pair,one] at h
  have nz : (Forms k 1 ⊓ LinearMap.ker L : Submodule k (PlaneRing k)) ≠ ⊥ := by
    intro eq
    rw [eq,finrank_bot] at h
    omega
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have ax : a*x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp hx.2)
  refine ⟨x,hx.1,nx,fun t ht => exactD.ge ⟨forms_mul hx.1 ht,LinearMap.mem_ker.mpr ?_⟩⟩
  change Y.mkQ (a*a*(x*t)) = 0
  apply (Submodule.Quotient.mk_eq_zero Y).mpr
  rw [show a*a*(x*t) = a*t*(a*x) by ring]
  exact Submodule.mul_mem_mul (forms_mul ha ht) ax

end FanoThreefolds.PanelE.GenusTwelveRecognition.Quadrics
