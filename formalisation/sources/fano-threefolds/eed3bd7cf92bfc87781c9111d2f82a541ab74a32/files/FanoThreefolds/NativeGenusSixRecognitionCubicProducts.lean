import FanoThreefolds.NativeGenusSixRecognitionJetCalculus
import FanoThreefolds.NativeGenusBoundDerivativePencil
import FanoThreefolds.NativeGenusBoundWedgeProduct
import FanoThreefolds.NativeGenusBoundProductRank
import FanoThreefolds.LowGenusQuadricRemainder

section Contraction
/-! A pencil of scalar contractions of a symmetric cubic cannot consist
entirely of forms of rank at least two. -/

open Module

universe u v w
namespace FanoThreefolds.PanelE.GenusSixRecognition

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [AddCommGroup V] [Module k V]

theorem proportional_minor (B : A →ₗ[k] Dual k A)
    (rank : finrank k (LinearMap.range B) ≤ 1) [FiniteDimensional k A]
    (x y z t : A) : B x z * B y t = B y z * B x t := by
  by_cases h : B x = 0
  · simp [h]
  have inc : Submodule.span k {B x} ≤ LinearMap.range B :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self B x)
  have eq := Submodule.eq_of_le_of_finrank_le inc
    (by rw [finrank_span_singleton h]; exact rank)
  have mem : B y ∈ Submodule.span k {B x} := eq.ge (LinearMap.mem_range_self B y)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  rw [← hc,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

variable [FiniteDimensional k A]

private theorem radical_eq {D : A →ₗ[k] V}
    (low : finrank k (LinearMap.range D) ≤ 2)
    (M : A →ₗ[k] A →ₗ[k] Dual k A)
    (sym : ∀ x y z, M x y z = M z y x)
    (flip : ∀ x y, M x y = M y x)
    (kill : ∀ a, D a = 0 → M a = 0)
    (large : ∀ a, D a ≠ 0 → 2 ≤ finrank k (LinearMap.range (M a)))
    (a : A) (ha : D a ≠ 0) :
    LinearMap.range (M a) = (LinearMap.ker D).dualAnnihilator ∧
    LinearMap.ker (M a) = LinearMap.ker D := by
  have sub : LinearMap.range (M a) ≤ (LinearMap.ker D).dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    apply ((LinearMap.ker D).mem_dualAnnihilator _).mpr
    intro t ht
    rw [sym,kill t ht]
    rfl
  have ker : LinearMap.ker D ≤ LinearMap.ker (M a) := by
    intro t ht
    apply LinearMap.mem_ker.mpr
    rw [flip,kill t ht]
    rfl
  have r := D.finrank_range_add_finrank_ker
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker D)
  have s := (M a).finrank_range_add_finrank_ker
  have h := large a ha
  exact ⟨Submodule.eq_of_le_of_finrank_le sub (by omega),
    (Submodule.eq_of_le_of_finrank_le ker (by omega)).symm⟩

/-- The linears acting on a cubic cannot have just two independent
contractions if every nonzero contraction has rank at least two. -/
theorem contraction_zero [IsAlgClosed k] (D : A →ₗ[k] V)
    (low : finrank k (LinearMap.range D) ≤ 2)
    (M : A →ₗ[k] A →ₗ[k] Dual k A)
    (sym : ∀ x y z, M x y z = M z y x)
    (flip : ∀ x y, M x y = M y x)
    (kill : ∀ a, D a = 0 → M a = 0)
    (large : ∀ a, D a ≠ 0 → 2 ≤ finrank k (LinearMap.range (M a))) :
    ∀ a, D a = 0 := by
  intro a
  by_contra ha
  let E := LinearMap.range (M a)
  have hi : 2 ≤ finrank k E := large a ha
  have eq := radical_eq low M sym flip kill large
  have ea := eq a ha
  have high : 2 ≤ finrank k (LinearMap.range D) := by
    have r := D.finrank_range_add_finrank_ker
    have s := (M a).finrank_range_add_finrank_ker
    rw [ea.2] at s
    exact hi.trans (by unfold E; omega)
  have outside : ¬ LinearMap.range D ≤ Submodule.span k {D a} := by
    intro inc
    have h := Submodule.finrank_mono inc
    rw [finrank_span_singleton ha] at h
    omega
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := Set.not_subset.mp
    (show ¬ (LinearMap.range D : Set V) ⊆ Submodule.span k {D a} from outside)
  have diff (c : k) : D (b - c • a) ≠ 0 := by
    rw [map_sub,map_smul]
    exact fun h => hb (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp h).symm⟩)
  have nb : D b ≠ 0 := fun h => hb (by rw [h]; exact Submodule.zero_mem _)
  have inc : LinearMap.range (M b) ≤ E := ((eq b nb).1.trans ea.1.symm).le
  let X : A →ₗ[k] E := (M a).rangeRestrict
  let Y : A →ₗ[k] E := (M b).codRestrict E (fun v => inc (LinearMap.mem_range_self _ v))
  have full : (⊥ : Submodule k E) = ⊤ := by
    refine GenusBound.Ratio.pencil_span (k := k) (E := ↥E) (F := A)
      (⊥ : Submodule k E) X Y ?_ ?_
    · intro v
      obtain ⟨x,hx⟩ := v.property
      have h : X x = v := Subtype.ext hx
      exact ⟨x,by rw [h,sub_self]; exact Submodule.zero_mem _⟩
    · intro c z hz
      have zz : Y z - c • X z = 0 := hz
      have v : M b z - c • M a z = 0 := congrArg Subtype.val zz
      have kh : z ∈ LinearMap.ker (M (b - c • a)) := by
        rw [map_sub,map_smul,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply]
        exact v
      rw [(eq _ (diff c)).2,← ea.2] at kh
      have hz' : X z = 0 := Subtype.ext kh
      exact hz'
  have dim : finrank k (⊥ : Submodule k E) = finrank k (⊤ : Submodule k E) :=
    congrArg (fun S : Submodule k E => finrank k S) full
  rw [finrank_top,finrank_bot] at dim
  omega

end FanoThreefolds.PanelE.GenusSixRecognition
end Contraction

section Cubics

/-! A base-point-free system of at least four ternary quadrics generates
all cubic forms after multiplication by the linear forms. -/

open Module MvPolynomial
open scoped Pointwise

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition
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
end FanoThreefolds.PanelE.GenusSixRecognition

end Cubics

section JetProducts

/-! Products of sections respect the order filtration. Their leading
forms span the product of the corresponding graded pieces. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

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


end Frame
end FanoThreefolds.PanelE.GenusSixRecognition
end JetProducts

section ProductLoss
/-! Product rank in primitive subspaces. -/
open Module
universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition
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

theorem primitive_exchanges {V U : Submodule k R} (prim : Primitive V) (sub : U ≤ V) :
    Exchanges U := by
  intro a ha b hb c hc d hd ne eq
  exact or_iff_not_imp_left.mpr (fun out => prim.line (sub ha) (sub hc) ne out (sub hb) (sub hd) eq)

end FanoThreefolds.PanelE.GenusSixRecognition
end ProductLoss
