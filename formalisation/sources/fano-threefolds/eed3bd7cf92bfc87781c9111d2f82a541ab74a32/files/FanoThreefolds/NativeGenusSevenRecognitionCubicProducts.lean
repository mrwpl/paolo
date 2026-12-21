import FanoThreefolds.NativeGenusSevenRecognitionContraction
import FanoThreefolds.NativeGenusSevenRecognitionJetCalculus
import FanoThreefolds.LowGenusQuadricRemainder

section Cubics

/-! A base-point-free system of at least four ternary quadrics generates
all cubic forms after multiplication by the linear forms. -/

open Module MvPolynomial
open scoped Pointwise

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition
noncomputable section

abbrev Forms (k : Type u) [Field k] (d : ℕ) := homogeneousSubmodule (Fin 3) k d

variable {k : Type u} [Field k]

theorem forms_rank_two (k : Type u) [Field k] : finrank k (Forms k 2) = 6 := by
  rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

theorem forms_rank_three (k : Type u) [Field k] : finrank k (Forms k 3) = 10 := by
  rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

theorem forms_product (n m : ℕ) : Forms k n * Forms k m = Forms k (n+m) := by
  have h := pow_add (Forms k 1) n m
  simpa only [Forms,homogeneousSubmodule_one_pow] using h.symm

theorem forms_mul {n m : ℕ} {x y : PlaneRing k} (hx : x ∈ Forms k n) (hy : y ∈ Forms k m) :
    x*y ∈ Forms k (n+m) := IsHomogeneous.mul hx hy

def axis (k : Type u) [Field k] (i : Fin 3) : Forms k 1 := ⟨MvPolynomial.X i,isHomogeneous_X k i⟩

def pairForms : Forms k 1 →ₗ[k] Forms k 1 →ₗ[k] Forms k 2 :=
  LinearMap.mk₂ k (fun (x y : Forms k 1) =>
    (⟨x.val * y.val,forms_mul x.property y.property⟩ : Forms k 2))
    (fun x y z => Subtype.ext (add_mul _ _ _))
    (fun c x y => Subtype.ext (smul_mul_assoc _ _ _))
    (fun x y z => Subtype.ext (mul_add _ _ _))
    (fun c x y => Subtype.ext (mul_smul_comm _ _ _))

def polarB (Q : Dual k (Forms k 2)) : Forms k 1 →ₗ[k] Dual k (Forms k 1) :=
  pairForms.compr₂ Q

theorem polarB_apply (Q : Dual k (Forms k 2)) (x y : Forms k 1) :
    polarB Q x y = Q ⟨x.val*y.val,forms_mul x.property y.property⟩ := rfl

theorem linear_reading (g : Dual k (Forms k 1)) (x : Forms k 1) :
    aeval (fun i => g (axis k i)) x.val = g x := by
  obtain ⟨u,h⟩ := (Forms k 1).subtype.exists_leftInverse_of_injective (Forms k 1).ker_subtype
  have ev (y : Forms k 1) : (g.comp u) y.val = g y :=
    congrArg g (LinearMap.congr_fun h y)
  have eq : (fun i => (g.comp u) (MvPolynomial.X i : PlaneRing k)) =
      (fun i => g (axis k i)) := funext fun i => ev (axis k i)
  rw [← eq,← read_linear (g.comp u) (fun i => (MvPolynomial.X i : PlaneRing k)) x.property]
  have idX : aeval (fun i => (MvPolynomial.X i : PlaneRing k)) (R := k) =
      AlgHom.id k (PlaneRing k) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X (R := k) (fun j => (MvPolynomial.X j : PlaneRing k)) i
  rw [idX]
  exact ev x

theorem quadrics_minor (Q : Dual k (Forms k 2))
    (r : finrank k (LinearMap.range (polarB Q)) ≤ 1) (x : Forms k 1)
    (F : Forms k 2) :
    aeval (fun i => polarB Q x (axis k i)) F.val = polarB Q x x * Q F := by
  let v := fun i => polarB Q x (axis k i)
  have span := forms_product (k := k) 1 1
  have gen : F.val ∈ Forms k 1 * Forms k 1 := span.ge F.property
  have key : ∀ g, (hg : g ∈ Forms k 1 * Forms k 1) →
      aeval v g = polarB Q x x * Q ⟨g,span.le hg⟩ := by
    intro g h
    refine Submodule.mul_induction_on' (C := fun G hG =>
      aeval v G = polarB Q x x * Q ⟨G,span.le hG⟩) ?_ ?_ h
    · intro G hG H hH
      let a : Forms k 1 := ⟨G,hG⟩
      let b : Forms k 1 := ⟨H,hH⟩
      have sym : polarB Q a x = polarB Q x a :=
        congrArg Q (Subtype.ext (mul_comm a.val x.val))
      have e := proportional_minor (polarB Q) r x a x b
      rw [sym] at e
      exact (map_mul (aeval v) G H).trans
        ((congrArg₂ (· * ·) (linear_reading (polarB Q x) a)
          (linear_reading (polarB Q x) b)).trans e.symm)
    · intro G hG H hH hg hh
      let a : Forms k 2 := ⟨G,span.le hG⟩
      let b : Forms k 2 := ⟨H,span.le hH⟩
      change aeval v (G+H) = polarB Q x x * Q (a+b)
      rw [map_add,map_add,mul_add,hg,hh]
  exact key _ gen

theorem nonzero_rank {W : Submodule k (PlaneRing k)} (free : FreeQuadrics W)
    (le : W ≤ Forms k 2) (Q : Dual k (Forms k 2)) (kill : ∀ G : Forms k 2, G.val ∈ W → Q G = 0)
    (nz : Q ≠ 0) : 2 ≤ finrank k (LinearMap.range (polarB Q)) := by
  by_contra! low
  have zero (x : Forms k 1) : (fun i => polarB Q x (axis k i)) = 0 := by
    apply free
    intro P hP
    have h := le hP
    have u := quadrics_minor Q (by omega) x ⟨P,h⟩
    rw [kill ⟨P,h⟩ hP,mul_zero] at u
    exact u
  have pair (x y : Forms k 1) : polarB Q x y = 0 := by
    have r := linear_reading (polarB Q x) y
    rw [zero] at r
    have h := evaluate_in (fun _ : Fin 3 => (0 : k)) (⊥ : Submodule k k)
      (fun _ => Submodule.zero_mem _) y.property
    rw [pow_one] at h
    exact r.symm.trans h
  apply nz
  apply LinearMap.ext
  intro F
  have span := forms_product (k := k) 1 1
  have gen : F.val ∈ Forms k 1 * Forms k 1 := span.ge F.property
  change Q ⟨F.val,span.le gen⟩ = 0
  refine Submodule.mul_induction_on' (C := fun G hG =>
    Q ⟨G,span.le hG⟩ = 0) ?_ ?_ gen
  · intro G hG H hH
    exact pair ⟨G,hG⟩ ⟨H,hH⟩
  · intro G hG H hH hg hh
    change Q (⟨G,span.le hG⟩ + ⟨H,span.le hH⟩) = 0
    rw [map_add,hg,hh,zero_add]

def contract (φ : Dual k (PlaneRing k)) : Forms k 1 →ₗ[k] Dual k (Forms k 2) :=
  LinearMap.mk₂ k (fun (x : Forms k 1) (y : Forms k 2) => φ (x.val*y.val))
    (fun x y z => by rw [Submodule.coe_add,add_mul,map_add])
    (fun c x y => by rw [Submodule.coe_smul,smul_mul_assoc,map_smul])
    (fun x y z => by rw [Submodule.coe_add,mul_add,map_add])
    (fun c x y => by rw [Submodule.coe_smul,mul_smul_comm,map_smul])

def polarMap : Dual k (Forms k 2) →ₗ[k] Forms k 1 →ₗ[k] Dual k (Forms k 1) where
  toFun := polarB
  map_add' _ _ := by apply LinearMap.ext; intro; apply LinearMap.ext; intro; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro; apply LinearMap.ext; intro; rfl

theorem annihilator_bound {W : Submodule k (PlaneRing k)} (le : W ≤ Forms k 2)
    (rank : 4 ≤ finrank k W) :
    finrank k (W.comap (Forms k 2).subtype).dualAnnihilator ≤ 2 := by
  let U := W.comap (Forms k 2).subtype
  have dim : finrank k U = finrank k W := by
    unfold U
    rw [← Submodule.finrank_map_subtype_eq (Forms k 2),Submodule.map_comap_subtype,
      inf_eq_right.mpr le]
  have r := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [forms_rank_two] at r
  change finrank k U.dualAnnihilator ≤ 2
  omega

theorem cubics_full [IsAlgClosed k] {W : Submodule k (PlaneRing k)}
    (le : W ≤ Forms k 2) (rank : 4 ≤ finrank k W) (free : FreeQuadrics W) :
    Forms k 1 * W = Forms k 3 := by
  apply le_antisymm ((mul_le_mul' le_rfl le).trans (forms_product 1 2).le)
  intro F hF
  by_contra bad
  obtain ⟨φ,nz,van⟩ := (Forms k 1 * W).exists_dual_map_eq_bot_of_notMem bad inferInstance
  let D := contract φ
  let M := polarMap.comp D
  have kill (a : Forms k 1) (Q : Forms k 2) (hQ : Q.val ∈ W) : D a Q = 0 := by
    have mem : φ (a.val*Q.val) ∈ (Forms k 1 * W).map φ :=
      ⟨_,Submodule.mul_mem_mul a.property hQ,rfl⟩
    rw [van] at mem
    exact mem
  have sub : LinearMap.range D ≤ (W.comap (Forms k 2).subtype).dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator (W := W.comap (Forms k 2).subtype) (D x)).mpr (kill x)
  have low := (Submodule.finrank_mono sub).trans (annihilator_bound le rank)
  have sym (x y z) : M x y z = M z y x := by
    change φ (x.val * (y.val * z.val)) = φ (z.val * (y.val * x.val))
    congr 1
    ring
  have flip (x y) : M x y = M y x := by
    apply LinearMap.ext
    intro z
    change φ (x.val * (y.val * z.val)) = φ (y.val * (x.val * z.val))
    rw [mul_left_comm]
  have zero : ∀ x, D x = 0 := contraction_zero D low M sym flip
    (fun x h => (congrArg polarMap h).trans (map_zero _))
    (fun x h => nonzero_rank free le (D x) (kill x) h)
  apply nz
  have gen : F ∈ Forms k 1 * Forms k 2 := (forms_product 1 2).ge hF
  refine Submodule.mul_induction_on gen ?_ ?_
  · intro x hx y hy
    exact LinearMap.congr_fun (zero ⟨x,hx⟩) ⟨y,hy⟩
  · intro x y hx hy
    rw [map_add,hx,hy,zero_add]

end
end FanoThreefolds.PanelE.GenusSevenRecognition

end Cubics

section JetProducts

/-! The order-four part of the actual product space has room for at
most fifteen independent sections.  Equality recovers the corrections
to all the leading linear syzygies. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition

open MvPolynomial Module
variable {k : Type u} [Field k] [CharZero k] {R : Type v} [CommRing R] [Algebra k R]
  {ρ : R →ₐ[k] k} {V U : Submodule k R}

theorem order_product (V U : Submodule k R) (ρ : R →ₐ[k] k) (n m : ℕ) :
    orderSpace V ρ n * orderSpace U ρ m ≤ orderSpace (V*U) ρ (n+m) :=
  Submodule.mul_le.mpr (fun _ hx _ hy => order_mul hx hy)

namespace Frame

variable (f : Frame ρ)

theorem leading_exact_product (V U : Submodule k R) (n m : ℕ) :
    (orderSpace V ρ n * orderSpace U ρ m).map (f.lead (n+m)) =
      f.leading V n * f.leading U m := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [f.lead_mul ha.2 hb.2]
      exact Submodule.mul_mem_mul ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,Submodule.mul_mem_mul hx hy,f.lead_mul hx.2 hy.2⟩

variable [IsAlgClosed k] (o : Orders V ρ) (free : FreeQuadrics (f.leading V 2))
include o free

theorem full_cubic : f.leading (V*V) 3 = Forms k 3 := by
  have r : 4 ≤ finrank k (f.leading V 2) := by
    have h := f.leading_second_rank o
    omega
  have sub := f.leading_product V V 1 2
  rw [f.leading_first o] at sub
  exact le_antisymm (f.leading_le _ _)
    ((cubics_full (f.leading_le V 2) r free).ge.trans sub)

theorem fourth_bound :
    finrank k (orderSpace (V*V) ρ 4) ≤ 15 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  have e := f.leading_rank (V*V) 3
  rw [f.full_cubic o free,forms_rank_three] at e
  have h := f.product_third_rank o
  exact Nat.le_of_add_le_add_left
    (show 10 + finrank k (orderSpace (V*V) ρ 4) ≤ 10 + 15 from e.le.trans h)

theorem full_square (rank : 15 ≤ finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R)) :
    orderSpace V ρ 2 * orderSpace V ρ 2 = orderSpace (V*V) ρ 4 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  letI := finite_orderSpace (V*V) ρ 4
  exact Submodule.eq_of_le_of_finrank_le (order_product V V ρ 2 2)
    ((f.fourth_bound o free).trans rank)

theorem correct_product (rank : 15 ≤ finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R))
    {x : R} (hx : x ∈ orderSpace (V*V) ρ 3) (van : f.lead 3 x = 0) :
    x ∈ orderSpace V ρ 2 * orderSpace V ρ 2 := by
  rw [f.full_square o free rank]
  exact ⟨hx.1,(f.lead_eq_zero_iff hx.2).mp van⟩

theorem triple_division (rank : 15 ≤ finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R))
    {t x : R} (ht : t ∈ orderSpace V ρ 3) (hx : x ∈ orderSpace V ρ 1) :
    t*x ∈ orderSpace V ρ 2 * orderSpace V ρ 2 := by
  have h := order_mul (V := V) (U := V) (ρ := ρ) (n := 3) (m := 1) ht hx
  rw [show 3 + 1 = 4 by decide] at h
  exact (f.full_square o free rank).ge h

theorem triple_multiples (rank : 15 ≤ finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R))
    {t : R} (ht : t ∈ orderSpace V ρ 3) {L : PlaneRing k} (h : L ∈ Forms k 1) :
    f.lead 3 t * L ∈ f.leading V 2 * f.leading V 2 := by
  obtain ⟨x,hx,eq⟩ := (f.leading_first o).ge h
  have prod := f.lead_mul (n := 3) (m := 1) (x := t) (y := x) ht.2 hx.2
  rw [show 3 + 1 = 2 + 2 by decide,eq] at prod
  exact (f.leading_exact_product V V 2 2).le
    ⟨t*x,f.triple_division o free rank ht hx,prod⟩

variable [IsDomain R]

theorem triple_bound {t : R} (ht : t ∈ orderSpace V ρ 3) (nz : t ≠ 0) :
    finrank k (f.leading (V*V) 4) ≤ 10 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  letI := finite_orderSpace (V*V) ρ 5
  let U := orderSpace V ρ 2
  let g := (LinearMap.mulLeft k t).domRestrict U
  have inc : LinearMap.range g ≤ orderSpace (V*V) ρ 5 := by
    rintro _ ⟨x,rfl⟩
    have mem := order_mul (V := V) (U := V) (ρ := ρ) (n := 3) (m := 2)
      (x := t) (y := x.val) ht x.property
    rw [show 3 + 2 = 5 by decide] at mem
    change t * x.val ∈ orderSpace (V*V) ρ 5
    exact mem
  have inj : Function.Injective g := fun _ _ h => Subtype.ext (mul_left_cancel₀ nz h)
  have low := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj inj] at low
  have five : finrank k U = 5 := o.dim_second
  have e := f.leading_rank (V*V) 4
  have b := f.fourth_bound o free
  have h : finrank k (f.leading (V*V) 4) + 5 ≤ 10 + 5 :=
    (Nat.add_le_add_left (five.ge.trans low) _).trans (e.le.trans b)
  exact Nat.le_of_add_le_add_right h

end Frame
end FanoThreefolds.PanelE.GenusSevenRecognition

end JetProducts

section PureVariation

/-! The differentiated obstruction for a quadric in the double sections.
The lifted fields need not commute outside the centre. -/

open MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Frame

variable {k : Type u} [Field k] [CharZero k] {R : Type v} [CommRing R] [IsDomain R]
    [Algebra k R] {ρ : R →ₐ[k] k} {V : Submodule k R}
    (f : Frame ρ)

theorem commutes_on_square (D δ : Derivation k R R) {z : R} (hz : z ∈ RingHom.ker ρ ^ 2) :
    ρ (D (δ z)) = ρ (δ (D z)) := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    have ax : ρ x = 0 := hx
    have ay : ρ y = 0 := hy
    simp only [Derivation.leibniz,smul_eq_mul,map_mul,map_add,ax,ay]
    ring
  · intro x y hx hy
    simp only [map_add,hx,hy]

theorem same_first (δ : Derivation k R R) {x y : R}
    (hx : x ∈ RingHom.ker ρ) (hy : y ∈ RingHom.ker ρ)
    (eq : f.lead 1 x = f.lead 1 y) : ρ (δ x) = ρ (δ y) := by
  have van : x-y ∈ RingHom.ker ρ ^ 1 := by rw [pow_one]; exact Ideal.sub_mem _ hx hy
  have h := ((f.double_iff (x-y)).mpr
    ((f.lead_eq_zero_iff van).mp (by rw [map_sub,eq,sub_self]))).2 δ
  rwa [map_sub,map_sub,sub_eq_zero] at h

theorem triple_second (D δ : Derivation k R R) {t : R} (h : t ∈ RingHom.ker ρ ^ 3) :
    ρ (D (δ t)) = 0 := by
  have e := lowers D 1 (lowers δ 2 h)
  rw [pow_one] at e
  exact e

noncomputable def partialForm (D : Derivation k R R) : PlaneRing k →ₗ[k] PlaneRing k :=
  (f.lead 1).comp (D.toLinearMap.comp (aeval (R := k) f.a).toLinearMap)

theorem partial_lead (D : Derivation k R R) {z : R} (hz : z ∈ RingHom.ker ρ ^ 2) :
    f.partialForm D (f.lead 2 z) = f.lead 1 (D z) := by
  have e := f.lead_high 1 (lowers D 2 (f.approx 2 hz))
  rw [map_sub,map_sub,sub_eq_zero] at e
  exact e.symm

theorem partial_mul (D : Derivation k R R) {p q : PlaneRing k}
    (hp : p ∈ Forms k 1) (hq : q ∈ Forms k 1) :
    f.partialForm D (p*q) = ρ (D (aeval f.a p)) • q + ρ (D (aeval f.a q)) • p := by
  obtain ⟨hp',ep⟩ := f.eval_homogeneous 1 hp
  obtain ⟨hq',eq⟩ := f.eval_homogeneous 1 hq
  change f.lead 1 (D (aeval f.a (p*q))) = _
  rw [map_mul,D.leibniz,smul_eq_mul,smul_eq_mul,map_add,
    mul_comm (aeval f.a p),mul_comm (aeval f.a q),f.lead_scaled 1 _ hp',
    f.lead_scaled 1 _ hq',ep,eq,f.lead_zero,f.lead_zero,
    MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul,add_comm]

noncomputable def fieldAt (p : Fin 3 → k) : Derivation k R R :=
  ∑ i, algebraMap k R (p i) • f.D i

theorem fieldAt_eq (p : Fin 3 → k) (x : R) :
    ρ (f.fieldAt p x) = aeval p (f.lead 1 x) := by
  rw [f.lead_one]
  simp only [fieldAt,Fin.sum_univ_three,Derivation.add_apply,Derivation.smul_apply,map_add,smul_eq_mul,
    map_sum,map_mul,ρ.commutes,aeval_X,aeval_C,Algebra.algebraMap_self_apply]

theorem partial_at_mul (p : Fin 3 → k) {a b : PlaneRing k}
    (ha : a ∈ Forms k 1) (hb : b ∈ Forms k 1) :
    f.partialForm (f.fieldAt p) (a*b) = aeval p a • b + aeval p b • a := by
  rw [f.partial_mul _ ha hb,f.fieldAt_eq,f.fieldAt_eq,
    (f.eval_homogeneous 1 ha).2,(f.eval_homogeneous 1 hb).2]

theorem partial_at (p : Fin 3 → k) {q : PlaneRing k} (hq : q ∈ Forms k 2) :
    aeval p (f.partialForm (f.fieldAt p) q) = 2 * aeval p q := by
  have h : q ∈ Forms k 1 * Forms k 1 := (forms_product 1 1).ge hq
  refine Submodule.mul_induction_on h ?_ ?_
  · intro a ha b hb
    rw [f.partial_at_mul p ha hb,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_mul]
    ring
  · intro a b ha hb
    simp only [map_add,ha,hb,mul_add]

open Polar

set_option maxHeartbeats 350000 in
theorem derivative_product (o : Orders V ρ)
    {u v w s t : R} (hu : u ∈ orderSpace V ρ 2)
    (hv : v ∈ orderSpace V ρ 2) (hw : w ∈ orderSpace V ρ 2)
    (hs : s ∈ orderSpace V ρ 2) (ht : t ∈ orderSpace V ρ 3)
    (rel : u*w-v*v+t*s = 0) (D : Derivation k R R)
    (eu : f.partialForm D (f.lead 2 u) = 0) (ev : f.partialForm D (f.lead 2 v) = 0)
    (ew : f.partialForm D (f.lead 2 w) = 0) :
    ∃ c ∈ orderSpace V ρ 1, f.lead 1 c = f.partialForm D (f.lead 2 s) ∧
      t*c ∈ orderSpace V ρ 2 * orderSpace V ρ 2 := by
  letI := o.finite
  have mem : f.partialForm D (f.lead 2 s) ∈ f.leading V 1 := by
    rw [f.leading_first o,f.partial_lead D hs.2]
    exact f.lead_homogeneous 1 _
  obtain ⟨c,hc,e⟩ := mem
  refine ⟨c,hc,e,?_⟩
  let Q := pair k u w - pair k v v + pair k t s
  let S := pair k t c
  have q : Q ∈ forms V :=
    Submodule.add_mem _ (Submodule.sub_mem _ (Polar.mem hu.1 hw.1) (Polar.mem hv.1 hv.1))
      (Polar.mem ht.1 hs.1)
  have p : S ∈ forms V := Polar.mem ht.1 hc.1
  have ht' := orderSpace_anti V ρ (by decide : 2 ≤ 3) ht
  have flat (ℓ : R →ₗ[k] k) : Double ρ (Q.2 ℓ) := by
    let U := orderSpace V ρ 2
    have h : Q ∈ forms U := Submodule.add_mem _
      (Submodule.sub_mem _ (Polar.mem hu hw) (Polar.mem hv hv)) (Polar.mem ht' hs)
    exact (f.double_iff _).mpr (polar_mem h ℓ).2
  have zero : ρ t = 0 := ((f.double_iff _).mpr ht'.2).1
  have zero' : ρ c = 0 := by
    have h := hc.2
    rw [pow_one] at h
    exact h
  have van (ℓ : R →ₗ[k] k) : ρ (S.2 ℓ) = 0 := by
    simp [S,zero,zero']
  have silent (z : R) (hz : z ∈ RingHom.ker ρ ^ 2)
      (h : f.partialForm D (f.lead 2 z) = 0) (δ : Derivation k R R) :
      ρ (D (δ z)) = 0 := by
    rw [f.partial_lead D hz] at h
    rw [commutes_on_square D δ hz]
    exact ((f.double_iff _).mpr ((f.lead_eq_zero_iff (lowers D 1 hz)).mp h)).2 δ
  have matched (ℓ : R →ₗ[k] k) (δ : Derivation k R R) :
      ρ (δ (S.2 ℓ)) = ρ (D (δ (Q.2 ℓ))) := by
    have hds := lowers D 1 hs.2
    rw [pow_one] at hds
    have link : ρ (δ c) = ρ (D (δ s)) := by
      rw [commutes_on_square D δ hs.2]
      exact f.same_first δ zero' hds (e.trans (f.partial_lead D hs.2))
    have high := ((f.double_iff _).mpr ht'.2).2 δ
    simp only [S,Q,pair_polar,Prod.snd_add,Prod.snd_sub,LinearMap.add_apply,
      LinearMap.sub_apply,map_sub,map_add,map_smul,Derivation.map_smul,high,link,
      silent _ hu.2 eu δ,silent _ hv.2 ev δ,silent _ hw.2 ew δ,
      triple_second D δ ht.2,smul_zero,add_zero,zero_add,sub_zero]
  exact o.varies.square (orderSpace_le V ρ 2)
    (fun x hx h => ⟨hx,(f.double_iff _).mp h⟩) q p rel flat D van matched

end FanoThreefolds.PanelE.GenusSevenRecognition.Frame

end PureVariation

section PrimitivePencil

/-! A two-dimensional family of multipliers cannot remain in a space
of dimension twelve together with all eight products by the triple section. -/

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

theorem pick_outside (K E : Submodule k R) [FiniteDimensional k E]
    (gt : finrank k E < finrank k K) : ∃ x ∈ K, x ∉ E := by
  by_contra! h
  have le : K ≤ E := fun _ hx => h _ hx
  exact gt.not_ge (Submodule.finrank_mono le)

theorem two_modulo_line (K : Submodule k R) (t : R) (nz : t ≠ 0) (high : 3 ≤ finrank k K) :
    ∃ x ∈ K, x ∉ Submodule.span k {t} ∧
      ∃ y ∈ K, ∀ c : k, y - c • x ∉ Submodule.span k {t} := by
  let T := Submodule.span k {t}
  have rt : finrank k T = 1 := finrank_span_singleton nz
  obtain ⟨x,hx,out⟩ := pick_outside K T (by omega)
  have nx : x ≠ 0 := fun h => out (by rw [h]; exact T.zero_mem)
  let P := Submodule.span k {x}
  have rp : finrank k P = 1 := finrank_span_singleton nx
  have e := Submodule.finrank_sup_add_finrank_inf_eq T P
  obtain ⟨y,hy,ny⟩ := pick_outside K (T ⊔ P) (by omega)
  refine ⟨x,hx,out,y,hy,?_⟩
  intro c h
  apply ny
  exact Submodule.mem_sup.mpr ⟨_,h,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩

private theorem full_modulo {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    {F : Type*} [AddCommGroup F] [Module k F] [FiniteDimensional k F]
    (S : Submodule k E) (g : F →ₗ[k] E) (t : F) (nz : t ≠ 0)
    (low : finrank k E ≤ 12) (r : finrank k S = 8) (d : finrank k F = 5)
    (meet : ∀ x, g x ∈ S → x ∈ Submodule.span k {t}) :
    ∀ z : E, ∃ x, z - g x ∈ S := by
  let L := S.mkQ.comp g
  have sub : LinearMap.ker L ≤ Submodule.span k {t} := by
    intro x hx
    exact meet x ((Submodule.Quotient.mk_eq_zero S).mp hx)
  have kdim := Submodule.finrank_mono sub
  rw [finrank_span_singleton nz] at kdim
  have rank := L.finrank_range_add_finrank_ker
  have size := S.finrank_quotient_add_finrank
  have sur : Function.Surjective L := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega)))
  intro z
  obtain ⟨x,hx⟩ := sur (S.mkQ z)
  exact ⟨x,(Submodule.Quotient.eq S).mp hx.symm⟩

variable [IsDomain R] [IsAlgClosed k]

theorem primitive_pencil {V A U K J : Submodule k R} [FiniteDimensional k J]
    (prim : Primitive V) (au : A ≤ V) (ua : U ≤ A) (ku : K ≤ U)
    (dimA : finrank k A = 8) (dimU : finrank k U = 5)
    (dimK : 3 ≤ finrank k K) (dimJ : finrank k J ≤ 12)
    {t : R} (ht : t ∈ U) (nz : t ≠ 0)
    (products : ∀ x ∈ K, ∀ u ∈ U, x*u ∈ J) (triple : ∀ x ∈ A, t*x ∈ J) :
    False := by
  letI : FiniteDimensional k U := Module.finite_of_finrank_pos (by rw [dimU]; decide)
  letI : FiniteDimensional k A := Module.finite_of_finrank_pos (by rw [dimA]; decide)
  let g := ((LinearMap.mulLeft k t).domRestrict A).codRestrict J (fun x => triple _ x.property)
  let S := LinearMap.range g
  have inj : Function.Injective g :=
    fun _ _ h => Subtype.ext (mul_left_cancel₀ nz (congrArg Subtype.val h))
  have rank : finrank k S = 8 := (LinearMap.finrank_range_of_inj inj).trans dimA
  let z : U := ⟨t,ht⟩
  have ne : z ≠ 0 := fun h => nz (congrArg Subtype.val h)
  let D (b : K) : U →ₗ[k] J := ((LinearMap.mulLeft k b.val).domRestrict U).codRestrict J
    (fun u => products _ b.property _ u.property)
  have meet (b : K) (out : b.val ∉ Submodule.span k {t}) (u : U)
      (mem : D b u ∈ S) : u ∈ Submodule.span k {z} := by
    obtain ⟨a,eq⟩ := mem
    have h := prim.line (au (ua ht)) (au (ua (ku b.property))) nz out
      (au a.property) (au (ua u.property)) (congrArg Subtype.val eq)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    exact Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext hc⟩
  have small (b : K) (u : U) (mem : u ∈ Submodule.span k {z}) : D b u ∈ S := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp mem
    refine ⟨⟨c • b.val,A.smul_mem c (ua (ku b.property))⟩,Subtype.ext ?_⟩
    change t*(c • b.val) = b.val*(c • t)
    rw [mul_smul_comm,mul_smul_comm,mul_comm]
  obtain ⟨x,hx,xout,y,hy,yout⟩ := two_modulo_line K t nz dimK
  let b : K := ⟨x,hx⟩
  let c : K := ⟨y,hy⟩
  have full : S = ⊤ := by
    refine GenusBound.Ratio.pencil_span (k := k) (E := ↥J) (F := ↥U) S (D b) (D c) ?_ ?_
    · exact full_modulo (k := k) (E := ↥J) (F := ↥U) S (D b) z ne dimJ rank dimU (meet b xout)
    · intro r u h
      have e : D (c - r • b) u = D c u - r • D b u := by
        apply Subtype.ext
        change (y-r • x)*u.val = y*u.val-r • (x*u.val)
        rw [sub_mul,smul_mul_assoc]
      exact small b u (meet (c - r • b) (yout r) u (by rw [e]; exact h))
  have top : (⊤ : Submodule k U) ≤ Submodule.span k {z} :=
    fun u _ => meet b xout u (by rw [full]; exact Submodule.mem_top)
  have dim := Submodule.finrank_mono top
  rw [finrank_top,dimU,finrank_span_singleton ne] at dim
  omega

end FanoThreefolds.PanelE.GenusSevenRecognition

end PrimitivePencil

section ProductLoss

/-! Four-dimensional systems whose products have deficient rank
supply a nontrivial equality of products. -/

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition
open GenusBound.Products

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]

noncomputable def multiplyInto (V : Submodule k R) : V →ₗ[k] V →ₗ[k] (V*V : Submodule k R) :=
  LinearMap.mk₂ k (fun (x y : V) =>
    (⟨x.val*y.val,Submodule.mul_mem_mul x.property y.property⟩ : (V*V : Submodule k R)))
    (fun x y z => Subtype.ext (add_mul x.val y.val z.val))
    (fun c x y => Subtype.ext (smul_mul_assoc c x.val y.val))
    (fun x y z => Subtype.ext (mul_add x.val y.val z.val))
    (fun c x y => Subtype.ext (mul_smul_comm c x.val y.val))

def Exchanges (V : Submodule k R) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, a ≠ 0 → a*b = c*d →
    c ∈ Submodule.span k {a} ∨ d ∈ Submodule.span k {a}

theorem exchange_rank (V : Submodule k R) [FiniteDimensional k V]
    (swap : Exchanges V) (high : 4 ≤ finrank k V) :
    4 * finrank k V - 6 ≤ finrank k (V*V : Submodule k R) := by
  letI := finite_product (V := V) (U := V)
  have sym (x y : V) : multiplyInto V x y = multiplyInto V y x := Subtype.ext (mul_comm _ _)
  refine product_rank (multiplyInto V) sym (product_identity _ sym ?_ ?_) high
  · intro a ne x y h
    have nz : a.val ≠ 0 := fun e => ne (Subtype.ext e)
    exact Subtype.ext (mul_left_cancel₀ nz (congrArg Subtype.val h))
  · intro a b c d h e
    have lift (z : V) (hz : z.val ∈ Submodule.span k {a.val}) :
        z ∈ Submodule.span k {a} := by
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hz
      exact Submodule.mem_span_singleton.mpr ⟨r,Subtype.ext hr⟩
    exact Or.imp (lift c) (lift d) (swap _ a.property _ b.property _ c.property _ d.property
      (fun z => h (Subtype.ext z)) (congrArg Subtype.val e))

theorem Primitive.exchanges {V U : Submodule k R} (prim : Primitive V) (sub : U ≤ V) :
    Exchanges U := by
  intro a ha b hb c hc d hd ne eq
  exact or_iff_not_imp_left.mpr (fun out => prim.line (sub ha) (sub hc) ne out (sub hb) (sub hd) eq)

theorem deficient_product {W : Submodule k R} (dim : finrank k W = 4)
    (small : finrank k (W*W : Submodule k R) ≤ 9) :
    ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, ∃ d ∈ W, a ≠ 0 ∧ a*b = c*d ∧
      c ∉ Submodule.span k {a} ∧ d ∉ Submodule.span k {a} := by
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [dim]; decide)
  have bad : ¬ Exchanges W := by
    intro good
    have h := exchange_rank W good dim.ge
    omega
  by_contra no
  exact bad (fun a ha b hb c hc d hd ne eq =>
    or_iff_not_imp_left.mpr (fun out => not_not.mp
      (fun od => no ⟨a,ha,b,hb,c,hc,d,hd,ne,eq,out,od⟩)))

theorem mul_image_rank (U : Submodule k R) {t : R} (nz : t ≠ 0) :
    finrank k (U.map (LinearMap.mulLeft k t)) = finrank k U := by
  let f := (LinearMap.mulLeft k t).domRestrict U
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (mul_left_cancel₀ nz h)
  have e := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at e
  exact e

namespace Frame
variable {V : Submodule k R} {ρ : R →ₐ[k] k}
    (f : Frame ρ) (o : Orders V ρ)

include o in
theorem rank_loss {t : R} (ht : t ∈ orderSpace V ρ 3) (nz : t ≠ 0) :
    finrank k (f.leading V 2 * f.leading V 2 : Submodule k (PlaneRing k)) + 5 ≤
      finrank k (orderSpace V ρ 2 * orderSpace V ρ 2 : Submodule k R) := by
  let U := orderSpace V ρ 2
  letI := o.finite
  letI : FiniteDimensional k U := finite_orderSpace V ρ 2
  letI := finite_product (V := U) (U := U)
  letI : FiniteDimensional k (U*U ⊓ LinearMap.ker (f.lead 4) : Submodule k R) :=
    Submodule.finiteDimensional_of_le (show U*U ⊓ LinearMap.ker (f.lead 4) ≤ U*U from inf_le_left)
  have inc : U.map (LinearMap.mulLeft k t) ≤ U*U ⊓ LinearMap.ker (f.lead 4) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨Submodule.mul_mem_mul (orderSpace_anti V ρ (by decide : 2 ≤ 3) ht) hx,
      f.lead_high 4 (order_mul ht hx).2⟩
  have b := Submodule.finrank_mono inc
  rw [mul_image_rank U nz] at b
  have five : finrank k U = 5 := o.dim_second
  rw [← f.leading_exact_product]
  exact (Nat.add_le_add (le_refl _) (five.ge.trans b)).trans
    (rank_split (U*U) (f.lead (2+2))).le

end Frame
end FanoThreefolds.PanelE.GenusSevenRecognition

end ProductLoss

section FactorGrid

/-! A nontrivial product equality among plane quadrics contains a
two-by-two grid of products of two pencils of linear forms. -/

open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition
variable {k : Type u} [Field k]

theorem prime_line (p : PlaneRing k) (hp : IsHomogeneous p 1) (nonzero : p ≠ 0) :
    Prime p := by
  have degree := hp.totalDegree nonzero
  apply Irreducible.prime
  refine ⟨fun u => ?_, ?_⟩
  · have h := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u).2
    omega
  intro a b eq
  have nz : a * b ≠ 0 := eq ▸ nonzero
  have na := left_ne_zero_of_mul nz
  have nb := right_ne_zero_of_mul nz
  have sum : a.totalDegree + b.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain na nb,← eq,degree]
  have unit {c : PlaneRing k} (ne : c ≠ 0) (d : c.totalDegree = 0) : IsUnit c := by
    have constant := totalDegree_eq_zero_iff_eq_C.mp d
    have h : c.coeff 0 ≠ 0 := fun z => ne (constant.trans (by simp [z]))
    have u : IsUnit (C (c.coeff 0) : PlaneRing k) := (isUnit_iff_ne_zero.mpr h).map C
    exact (congrArg IsUnit constant).mpr u
  by_cases ca : a.totalDegree = 0
  · exact Or.inl (unit na ca)
  exact Or.inr (unit nb (by omega))

theorem scalar_of_dvd {n : ℕ} {x y : PlaneRing k} (hx : x ∈ Forms k n) (hy : y ∈ Forms k n)
    (nx : x ≠ 0) (dvd : x ∣ y) : y ∈ Submodule.span k {x} := by
  by_cases z : y = 0
  · rw [z]; exact Submodule.zero_mem _
  obtain ⟨t,ht⟩ := dvd
  have nt : t ≠ 0 := right_ne_zero_of_mul (ht ▸ z : x*t ≠ 0)
  have rank := IsHomogeneous.totalDegree hy z
  rw [ht,totalDegree_mul_of_isDomain nx nt,IsHomogeneous.totalDegree hx nx] at rank
  apply Submodule.mem_span_singleton.mpr
  refine ⟨t.coeff 0,?_⟩
  rw [MvPolynomial.smul_eq_C_mul,← totalDegree_eq_zero_iff_eq_C.mp
    (show t.totalDegree = 0 by omega),mul_comm,← ht]

theorem divide_quadric {x y : PlaneRing k} (hx : x ∈ Forms k 1) (hy : y ∈ Forms k 2)
    (nx : x ≠ 0) (dvd : x ∣ y) : ∃ t ∈ Forms k 1, y = x*t := by
  by_cases z : y = 0
  · exact ⟨0,Submodule.zero_mem _,by rw [z,mul_zero]⟩
  obtain ⟨t,e⟩ := dvd
  have nt : t ≠ 0 := right_ne_zero_of_mul (e ▸ z : x*t ≠ 0)
  have rank := IsHomogeneous.totalDegree hy z
  rw [e,totalDegree_mul_of_isDomain nx nt,IsHomogeneous.totalDegree hx nx] at rank
  have parts : t = homogeneousComponent 0 t + homogeneousComponent 1 t := by
    simpa only [show t.totalDegree = 1 by omega,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
      using (sum_homogeneousComponent t).symm
  refine ⟨homogeneousComponent 1 t,homogeneousComponent_mem 1 t,?_⟩
  have h := congrArg (homogeneousComponent 2) (e.trans (congrArg (x * ·) parts))
  have a : (x * homogeneousComponent 0 t).IsHomogeneous 1 :=
    IsHomogeneous.mul hx (homogeneousComponent_isHomogeneous 0 t)
  have b : (x * homogeneousComponent 1 t).IsHomogeneous 2 :=
    IsHomogeneous.mul hx (homogeneousComponent_isHomogeneous 1 t)
  have van : homogeneousComponent 2 (x * homogeneousComponent 0 t) = 0 :=
    (homogeneousComponent_of_mem (m := 2) a).trans (if_neg (by decide : (2 : ℕ) ≠ 1))
  simpa only [mul_add,map_add,van,zero_add,homogeneousComponent_eq_self b,
    homogeneousComponent_eq_self hy] using h

def Grid (W : Submodule k (PlaneRing k)) : Prop :=
  ∃ x ∈ Forms k 1, ∃ y ∈ Forms k 1, ∃ z ∈ Forms k 1, ∃ t ∈ Forms k 1,
    x ≠ 0 ∧ y ∉ Submodule.span k {x} ∧ z ≠ 0 ∧ t ∉ Submodule.span k {z} ∧
    x*z ∈ W ∧ x*t ∈ W ∧ y*z ∈ W ∧ y*t ∈ W

private theorem oriented_grid {W : Submodule k (PlaneRing k)} (le : W ≤ Forms k 2)
    {x z b c d : PlaneRing k} (hx : x ∈ Forms k 1) (hz : z ∈ Forms k 1)
    (ha : x*z ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W) (ne : x*z ≠ 0)
    (eq : (x*z)*b = c*d) (oc : c ∉ Submodule.span k {x*z}) (od : d ∉ Submodule.span k {x*z})
    (dvd : x ∣ c) : Grid W := by
  have nx := left_ne_zero_of_mul ne
  have nz := right_ne_zero_of_mul ne
  obtain ⟨t,ht,rfl⟩ := divide_quadric hx (le hc) nx dvd
  have nt : t ∉ Submodule.span k {z} := by
    intro h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact oc (Submodule.mem_span_singleton.mpr ⟨r,(mul_smul_comm r x z).symm⟩)
  have step : z*b = t*d := mul_left_cancel₀ nx (by rw [← mul_assoc,← mul_assoc,eq])
  have zd : z ∣ d :=
    ((prime_line z hz nz).dvd_or_dvd (show z ∣ t*d from ⟨b,step.symm⟩)).resolve_left
      (fun h => nt (scalar_of_dvd hz ht nz h))
  obtain ⟨y,hy,rfl⟩ := divide_quadric hz (le hd) nz zd
  have ny : y ∉ Submodule.span k {x} := by
    intro h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact od (Submodule.mem_span_singleton.mpr ⟨r,by rw [mul_smul_comm,mul_comm z x]⟩)
  have same : y*t = b := mul_left_cancel₀ nz (by rw [step]; ring)
  exact ⟨x,hx,y,hy,z,hz,t,ht,nx,ny,nz,nt,ha,hc,(mul_comm z y) ▸ hd,same.symm ▸ hb⟩

theorem grid_of_small_products [IsAlgClosed k] [CharZero k] {W : Submodule k (PlaneRing k)}
    (le : W ≤ Forms k 2) (rank : finrank k W = 4)
    (small : finrank k (W*W : Submodule k (PlaneRing k)) ≤ 9) : Grid W := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ne,eq,oc,od⟩ := deficient_product rank small
  have split : ∃ x z : Forms k 1, a = x.val*z.val := by
    by_contra no
    have pr := QuadricFactorial.prime_quadratic_of_no_linear_product ⟨a,le ha⟩ no
    rcases pr.dvd_or_dvd (show a ∣ c*d from ⟨b,eq.symm⟩) with l | r
    · exact oc (scalar_of_dvd (le ha) (le hc) ne l)
    · exact od (scalar_of_dvd (le ha) (le hd) ne r)
  obtain ⟨x,z,rfl⟩ := split
  have prime := prime_line x.val x.property (left_ne_zero_of_mul ne)
  rcases prime.dvd_or_dvd (show x.val ∣ c*d from ⟨z.val*b,by rw [← eq,mul_assoc]⟩) with l | r
  · exact oriented_grid le x.property z.property ha hb hc hd ne eq oc od l
  · exact oriented_grid le x.property z.property ha hb hd hc ne (eq.trans (mul_comm _ _)) od oc r

end FanoThreefolds.PanelE.GenusSevenRecognition

end FactorGrid
