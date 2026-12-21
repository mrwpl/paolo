import FanoThreefolds.NativeGenusSevenRecognitionVariation
import FanoThreefolds.NativeGenusBoundWedgeProduct
import FanoThreefolds.NativeGenusBoundMarkJets
import FanoThreefolds.LowGenusSmoothAffinePoint
import FanoThreefolds.NativeGenusSevenRecognitionSpace

section Polar

/-! Quadratic equations represented by their values and all their polar
linear forms. The original chart algebra contains the linear system. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition
open Module

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

abbrev Polar (k : Type u) (R : Type v) [Field k] [CommRing R] [Algebra k R] :=
  R × ((R →ₗ[k] k) →ₗ[k] R)

namespace Polar
noncomputable section

def pair (k : Type u) [Field k] [Algebra k R] (x y : R) : Polar k R :=
  (x*y,{ toFun := fun f => f x • y + f y • x
         map_add' := by
           intro f g
           simp only [LinearMap.add_apply,add_smul]
           exact add_add_add_comm _ _ _ _
         map_smul' := by
           intro a f
           simp only [LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,mul_smul] })

@[simp] theorem pair_value (x y : R) : (pair k x y).1 = x*y := rfl
@[simp] theorem pair_polar (x y : R) (f : R →ₗ[k] k) :
    (pair k x y).2 f = f x • y + f y • x := rfl

set_option maxHeartbeats 320000 in
private def bilinear : R →ₗ[k] R →ₗ[k] Polar k R where
  toFun x := {
    toFun := fun y => pair k x y
    map_add' := by
      intro y z
      refine Prod.ext (mul_add _ _ _) (LinearMap.ext fun f => ?_)
      change f x • (y+z) + f (y+z) • x = (f x • y + f y • x) + (f x • z + f z • x)
      simp only [map_add,smul_add,add_smul]
      exact add_add_add_comm _ _ _ _
    map_smul' := by
      intro a y
      refine Prod.ext (mul_smul_comm _ _ _) (LinearMap.ext fun f => ?_)
      change f x • (a • y) + f (a • y) • x = a • (f x • y + f y • x)
      rw [map_smul,smul_eq_mul,mul_smul,smul_add,smul_comm (f x)] }
  map_add' x y := by
    refine LinearMap.ext fun z => Prod.ext (add_mul _ _ _) (LinearMap.ext fun f => ?_)
    change f (x+y) • z + f z • (x+y) = (f x • z + f z • x) + (f y • z + f z • y)
    rw [map_add,add_smul,smul_add,add_add_add_comm]
  map_smul' a x := by
    refine LinearMap.ext fun y => Prod.ext (smul_mul_assoc _ _ _) (LinearMap.ext fun f => ?_)
    change f (a • x) • y + f y • (a • x) = a • (f x • y + f y • x)
    rw [map_smul,smul_eq_mul,mul_smul,smul_add,smul_comm (f y)]

def forms (V : Submodule k R) : Submodule k (Polar k R) :=
  Submodule.span k (Set.range fun z : V × V => pair k (z.1 : R) z.2)

theorem mem {V : Submodule k R} {x y : R} (hx : x ∈ V) (hy : y ∈ V) :
    pair k x y ∈ forms V :=
  Submodule.subset_span ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩

theorem finite_forms (V : Submodule k R) [FiniteDimensional k V] :
    FiniteDimensional k (forms V) := by
  classical
  let b := Module.finBasis k V
  let B : V →ₗ[k] V →ₗ[k] Polar k R :=
    LinearMap.mk₂ k (fun x y => pair k x.val y.val)
      (fun x y z => LinearMap.congr_fun (map_add (bilinear (k:=k)) x.val y.val) z.val)
      (fun a x y => LinearMap.congr_fun (map_smul (bilinear (k:=k)) a x.val) y.val)
      (fun x y z => map_add (bilinear (k:=k) x.val) y.val z.val)
      (fun a x y => map_smul (bilinear (k:=k) x.val) a y.val)
  let f (p : Fin (finrank k V) × Fin (finrank k V)) := B (b p.1) (b p.2)
  let W := Submodule.span k (Set.range f)
  letI : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range f)
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨x,y⟩,rfl⟩
  change B x y ∈ W
  rw [← b.sum_repr x,← b.sum_repr y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
  exact Submodule.sum_mem W fun i _ => W.smul_mem _ (Submodule.sum_mem W fun j _ =>
    W.smul_mem _ (Submodule.subset_span ⟨(j,i),rfl⟩))

theorem symmetric {V : Submodule k R} {Q : Polar k R} (h : Q ∈ forms V)
    (f g : R →ₗ[k] k) : f (Q.2 g) = g (Q.2 f) := by
  refine Submodule.span_induction (p := fun P _ => f (P.2 g) = g (P.2 f)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    simp only [pair_polar,map_add,map_smul,smul_eq_mul]
    ring
  · simp
  · intro a b _ _ ha hb
    change f (a.2 g + b.2 g) = g (a.2 f + b.2 f)
    rw [map_add,map_add,ha,hb]
  · intro c a _ ha
    change f (c • a.2 g) = g (c • a.2 f)
    rw [map_smul,map_smul,ha]

private theorem coordinates (V : Submodule k R) [FiniteDimensional k V] :
    ∃ (n : ℕ) (b : Fin n → R) (f : Fin n → R →ₗ[k] k),
      ∀ x ∈ V, ∑ i, f i x • b i = x := by
  let e := Module.finBasis k V
  obtain ⟨L,hL⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  refine ⟨finrank k V,fun i => e i,fun i => (e.coord i).comp L,?_⟩
  intro x hx
  have eq : L x = ⟨x,hx⟩ := LinearMap.congr_fun hL ⟨x,hx⟩
  have h := congrArg V.subtype ((e.sum_repr (L x)).trans eq)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

private theorem contract {n : ℕ} (b : Fin n → R) (f : Fin n → R →ₗ[k] k)
    (x y : R) (hx : ∑ i, f i x • b i = x) (hy : ∑ i, f i y • b i = y)
    (A : R →ₗ[k] R) :
    ∑ i, A (b i) * (pair k x y).2 (f i) = A x * y + A y * x := by
  have left (z w : R) (hz : ∑ i, f i z • b i = z) :
      ∑ i, A (b i) * (f i z • w) = A z * w := by
    calc
      _ = A (∑ i, f i z • b i) * w := by
        simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,mul_smul_comm]
      _ = _ := by rw [hz]
  simp only [pair_polar,mul_add,Finset.sum_add_distrib,left x y hx,left y x hy]

set_option maxHeartbeats 450000 in
private theorem trace_comparison {V : Submodule k R} {n : ℕ} (b : Fin n → R)
    (f : Fin n → R →ₗ[k] k) (basis : ∀ x ∈ V, ∑ i, f i x • b i = x)
    (A : R →ₗ[k] R) (pres : ∀ x, A x ∈ V) {Q : Polar k R} (h : Q ∈ forms V) :
    (∑ i, b i * Q.2 (f i)) = Q.1 + Q.1 ∧
    (∑ i, A (b i) * Q.2 (f i)) = ∑ i, b i * Q.2 ((f i).comp A) := by
  refine Submodule.span_induction (p := fun P _ =>
    (∑ i, b i * P.2 (f i)) = P.1 + P.1 ∧
    (∑ i, A (b i) * P.2 (f i)) = ∑ i, b i * P.2 ((f i).comp A)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    constructor
    · have c := contract b f x y (basis x x.property) (basis y y.property) (LinearMap.id)
      simpa only [LinearMap.id_apply,pair_value,mul_comm] using c
    · rw [contract b f x y (basis x x.property) (basis y y.property) A]
      have aux (v w : R) : ∑ i, b i * (f i (A v) • w) = A v * w := by
        have c := congrArg (· * w) (basis _ (pres v))
        simpa only [Finset.sum_mul,smul_mul_assoc,mul_smul_comm] using c
      simp only [pair_polar,LinearMap.comp_apply,mul_add,Finset.sum_add_distrib,aux]
  · simp
  · intro Q S _ _ hQ hS
    change (∑ i, b i * (Q.2 (f i) + S.2 (f i))) = Q.1 + S.1 + (Q.1 + S.1) ∧
      (∑ i, A (b i) * (Q.2 (f i) + S.2 (f i))) =
        ∑ i, b i * (Q.2 ((f i).comp A) + S.2 ((f i).comp A))
    constructor
    · rw [show (∑ i, b i * (Q.2 (f i) + S.2 (f i))) =
          (∑ i, b i * Q.2 (f i)) + ∑ i, b i * S.2 (f i) by
            simp only [mul_add,Finset.sum_add_distrib],hQ.1,hS.1]
      exact add_add_add_comm _ _ _ _
    · simp only [mul_add,Finset.sum_add_distrib,hQ.2,hS.2]
  · intro a Q _ hQ
    change (∑ i, b i * (a • Q.2 (f i))) = a • Q.1 + a • Q.1 ∧
      (∑ i, A (b i) * (a • Q.2 (f i))) = ∑ i, b i * (a • Q.2 ((f i).comp A))
    constructor
    · simp only [mul_smul_comm,← Finset.smul_sum,hQ.1,smul_add]
    · simp only [mul_smul_comm,← Finset.smul_sum,hQ.2]

/-- When every polar belongs to U, the product value belongs to the
square of U. This applies to a corrected relation as well. -/
theorem is_pure [CharZero k] {V U : Submodule k R} [FiniteDimensional k V]
    (sub : U ≤ V) {Q : Polar k R} (h : Q ∈ forms V)
    (inside : ∀ f, Q.2 f ∈ U) : Q.1 ∈ U*U := by
  obtain ⟨n,b,f,basis⟩ := coordinates V
  obtain ⟨L,hL⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let A := U.subtype.comp L
  have fix (x) (hx : x ∈ U) : A x = x := congrArg U.subtype (LinearMap.congr_fun hL ⟨x,hx⟩)
  have im (x) : A x ∈ U := (L x).property
  have stable (g : R →ₗ[k] k) : Q.2 (g.comp A) = Q.2 g := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro l
    rw [map_sub,symmetric h,symmetric h l g,LinearMap.comp_apply,fix _ (inside l),sub_self]
  obtain ⟨twice,tri⟩ := trace_comparison b f basis A (fun x => sub (im x)) h
  simp only [stable,twice] at tri
  have mem : (2 : k) • Q.1 ∈ U*U := by
    rw [two_smul,← tri]
    exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (im _) (inside _)
  simpa only [inv_smul_smul₀ (two_ne_zero (α := k))] using
    (U*U : Submodule k R).smul_mem (2 : k)⁻¹ mem

end
end Polar
end FanoThreefolds.PanelE.GenusSevenRecognition

end Polar

section PolarVariation

/-! A relation among the double-point sections varies at a general mark.
An explicitly matched first variation is then forced into their square. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Polar

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

theorem polar_mem {V : Submodule k R} {Q : Polar k R} (h : Q ∈ forms V) (f : R →ₗ[k] k) :
    Q.2 f ∈ V := by
  refine Submodule.span_induction (p := fun P _ => P.2 f ∈ V) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    exact V.add_mem (V.smul_mem _ y.property) (V.smul_mem _ x.property)
  · exact V.zero_mem
  · exact fun _ _ _ _ hq hs => V.add_mem hq hs
  · exact fun a _ _ hq => V.smul_mem a hq

def Double (ρ : R →ₐ[k] k) (z : R) : Prop :=
  ρ z = 0 ∧ ∀ D : Derivation k R R, ρ (D z) = 0

def Varies (V : Submodule k R) (ρ : R →ₐ[k] k) : Prop :=
  ∀ Q ∈ forms V, Q.1 = 0 → (∀ f, Double ρ (Q.2 f)) →
    ∀ D : Derivation k R R, ∃ W ∈ forms V, W.1 = 0 ∧ ∀ f : R →ₗ[k] k,
      ρ (W.2 f) = 0 ∧ ∀ δ : Derivation k R R, ρ (δ (W.2 f)) + ρ (D (δ (Q.2 f))) = 0

variable [IsDomain R]

set_option maxHeartbeats 400000 in
theorem variation_open (V : Submodule k R) [FiniteDimensional k V] :
    ∃ u : R, u ≠ 0 ∧ ∀ ρ : R →ₐ[k] k, ρ u ≠ 0 → Varies V ρ := by
  let K : Submodule k (Polar k R) := forms V ⊓ LinearMap.ker (LinearMap.fst k R ((R →ₗ[k] k) →ₗ[k] R))
  letI := finite_forms V
  letI : FiniteDimensional k K := Submodule.finiteDimensional_of_le
    (show K ≤ forms V from inf_le_left)
  let A (f : R →ₗ[k] k) : K →ₗ[k] R :=
    { toFun := fun Q => Q.val.2 f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T (p : (R →ₗ[k] k) × Option (Derivation k R R)) : K →ₗ[k] R :=
    match p.2 with
    | none => A p.1
    | some δ => δ.toLinearMap.comp (A p.1)
  obtain ⟨u,nz,uniform⟩ := kernel_variation (k := k) (R := R) (V := ↥K)
    (ι := (R →ₗ[k] k) × Option (Derivation k R R)) T
  refine ⟨u,nz,?_⟩
  intro ρ hu Q hQ eq flat D
  let q : K := ⟨Q,hQ,LinearMap.mem_ker.mpr eq⟩
  have kill (p) : ρ (T p q) = 0 := by
    obtain ⟨f,t⟩ := p
    cases t with
    | none => exact (flat f).1
    | some δ => exact (flat f).2 δ
  obtain ⟨w,var⟩ := uniform ρ hu q kill D
  refine ⟨w.val,w.property.1,LinearMap.mem_ker.mp w.property.2,fun f => ⟨?_,fun δ => ?_⟩⟩
  · have h : ρ (w.val.2 f) + ρ (D (Q.2 f)) = 0 := var (f,none)
    rwa [(flat f).2 D,add_zero] at h
  · exact var (f,some δ)

variable {V U : Submodule k R} [FiniteDimensional k V] {ρ : R →ₐ[k] k}

/-- Compare a proposed variation S to the section supplied by the
constant-rank open. The value of S is a product sum of double sections. -/
theorem Varies.square [CharZero k] (vary : Varies V ρ)
    (sub : U ≤ V) (inside : ∀ x ∈ V, Double ρ x → x ∈ U)
    {Q S : Polar k R} (hQ : Q ∈ forms V) (hS : S ∈ forms V)
    (eq : Q.1 = 0) (flat : ∀ f, Double ρ (Q.2 f))
    (D : Derivation k R R) (van : ∀ f, ρ (S.2 f) = 0)
    (matchJet : ∀ (f : R →ₗ[k] k) (δ : Derivation k R R),
      ρ (δ (S.2 f)) = ρ (D (δ (Q.2 f)))) :
    S.1 ∈ U*U := by
  obtain ⟨W,hW,zero,step⟩ := vary Q hQ eq flat D
  have mem : W+S ∈ forms V := (forms V).add_mem hW hS
  have good (f) : (W+S).2 f ∈ U := by
    refine inside _ (polar_mem mem f) ⟨?_,?_⟩
    · change ρ (W.2 f + S.2 f) = 0
      rw [map_add,(step f).1,van,add_zero]
    · intro δ
      change ρ (δ (W.2 f + S.2 f)) = 0
      rw [map_add,map_add,matchJet]
      exact (step f).2 δ
  have sq : W.1 + S.1 ∈ U*U := is_pure sub mem good
  rwa [zero,zero_add] at sq

end FanoThreefolds.PanelE.GenusSevenRecognition.Polar

end PolarVariation

section DifferentialFrame

/-! Three parameters at a smooth rational point and global vector fields dual at the point. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]

structure Frame (ρ : A →ₐ[k] k) where
  a : Fin 3 → A
  D : Fin 3 → Derivation k A A
  van : ∀ i, ρ (a i) = 0
  coord : ∀ i j, ρ (D i (a j)) = if j = i then 1 else 0
  detect : ∀ x, ρ x = 0 → (∀ i, ρ (D i x) = 0) → x ∈ RingHom.ker ρ ^ 2

private theorem cotangent_frame {V : Type v} [AddCommGroup V] [Module k V]
    (g : V →ₗ[k] k) (sur : Function.Surjective g) (dim : Module.finrank k V = 4) :
    ∃ (v : Fin 3 → V) (L : Fin 3 → V →ₗ[k] k),
      (∀ i, g (v i) = 0) ∧ (∀ i j, L i (v j) = if j = i then 1 else 0) ∧
      ∀ x, g x = 0 → (∀ i, L i x = 0) → x = 0 := by
  letI : Module.Finite k V := Module.finite_of_finrank_pos (by omega)
  have r := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self] at r
  let K := LinearMap.ker g
  have rk : Module.finrank k K = 3 := by unfold K; omega
  let b : K ≃ₗ[k] (Fin 3 → k) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [rk])
  obtain ⟨h,inv⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have left (z : K) : h (K.subtype z) = z := LinearMap.congr_fun inv z
  refine ⟨fun j => K.subtype (b.symm (Pi.single j 1)),
    fun i => (LinearMap.proj i).comp (b.toLinearMap.comp h), fun i => (b.symm (Pi.single i 1)).property,
    fun i j => ?_, fun x hx hh => ?_⟩
  · change b (h (K.subtype (b.symm (Pi.single j 1)))) i = _
    rw [left,b.apply_symm_apply]
    simp [Pi.single_apply,eq_comm]
  · let z : K := ⟨x,hx⟩
    have zero : b (h (K.subtype z)) = 0 := funext hh
    rw [left] at zero
    exact congrArg K.subtype (b.injective (zero.trans (map_zero b).symm))

private theorem lift_field [Algebra.FormallySmooth k A] (ρ : A →ₐ[k] k)
    (δ : A →ₗ[k] k) (one : δ 1 = 0)
    (prod : ∀ a b : A, δ (a*b) = ρ a * δ b + δ a * ρ b) :
    ∃ X : Derivation k A A, ∀ a, ρ (X a) = δ a := by
  letI : Algebra A k := ρ.toRingHom.toAlgebra
  letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun c => (ρ.commutes c).symm)
  let d : Derivation k A k :=
    { toLinearMap := δ
      map_one_eq_zero' := one
      leibniz' := fun a b => (prod a b).trans (by
        change ρ a * δ b + δ a * ρ b = ρ a * δ b + ρ b * δ a
        rw [mul_comm (δ a)]) }
  let π : A →ₗ[A] k :=
    { toFun := ρ
      map_add' := map_add ρ
      map_smul' := fun a b => map_mul ρ a b }
  have sur : Function.Surjective π := fun t => ⟨algebraMap k A t,ρ.commutes t⟩
  obtain ⟨G,hG⟩ := Module.projective_lifting_property π d.liftKaehlerDifferential sur
  refine ⟨G.compDer (KaehlerDifferential.D k A),fun a => ?_⟩
  exact (LinearMap.congr_fun hG (KaehlerDifferential.D k A a)).trans
    (Derivation.liftKaehlerDifferential_comp_D d a)

private theorem lift_coordinate [Algebra.FormallySmooth k A] (ρ : A →ₐ[k] k)
    (L : (A ⧸ RingHom.ker ρ ^ 2) →ₗ[k] k) :
    ∃ X : Derivation k A A, ∀ a, ρ a = 0 →
      ρ (X a) = L (Ideal.Quotient.mk (RingHom.ker ρ ^ 2) a) := by
  let m := RingHom.ker ρ
  let J := A ⧸ m^2
  let p := Ideal.Quotient.mkₐ k (m^2)
  let D (a : A) := L (p a) - ρ a * L 1
  have prod (a b : A) : D (a*b) = ρ a * D b + D a * ρ b := by
    have mem (t : A) : t - algebraMap k A (ρ t) ∈ m := by
      change ρ (t - algebraMap k A (ρ t)) = 0
      rw [map_sub,ρ.commutes,Algebra.algebraMap_self_apply,sub_self]
    have zero : p ((a - algebraMap k A (ρ a)) * (b - algebraMap k A (ρ b))) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pow_two]
      exact Ideal.mul_mem_mul (mem a) (mem b)
    have eq : p (a*b) = ρ a • p b + ρ b • p a - (ρ a * ρ b) • (1 : J) := by
      rw [map_mul,map_sub,map_sub,p.commutes,p.commutes] at zero
      rw [map_mul,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_one]
      exact sub_eq_zero.mp ((show p a * p b -
          (algebraMap k J (ρ a) * p b + algebraMap k J (ρ b) * p a -
          algebraMap k J (ρ a) * algebraMap k J (ρ b)) =
          (p a - algebraMap k J (ρ a)) * (p b - algebraMap k J (ρ b)) by ring).trans zero)
    unfold D
    rw [eq,map_sub,map_add,map_smul,map_smul,map_smul,map_mul ρ]
    simp only [smul_eq_mul]
    ring
  let δ := L.comp p.toLinearMap - ρ.toLinearMap.smulRight (L 1)
  have one : δ 1 = 0 := by
    change L (p 1) - ρ 1 * L 1 = 0
    rw [map_one p,map_one ρ,one_mul,sub_self]
  obtain ⟨X,h⟩ := lift_field ρ δ one prod
  refine ⟨X,fun a ha => (h a).trans ?_⟩
  change L (p a) - ρ a * L 1 = L (p a)
  rw [ha,zero_mul,sub_zero]

theorem exists_frame [Algebra.FormallySmooth k A] (ρ : A →ₐ[k] k)
    (dim : Module.finrank k (A ⧸ RingHom.ker ρ^2) = 4) : Nonempty (Frame ρ) := by
  let m := RingHom.ker ρ
  let χ := Ideal.Quotient.liftₐ (m^2) ρ (fun a h =>
    RingHom.mem_ker.mp (show a ∈ m from Ideal.pow_le_self (by decide : 2 ≠ 0) h))
  have sur : Function.Surjective χ.toLinearMap := fun t =>
    ⟨algebraMap k _ t,χ.commutes t⟩
  obtain ⟨v,L,van,coord,sep⟩ := cotangent_frame χ.toLinearMap sur dim
  choose a ha using fun j => Ideal.Quotient.mk_surjective (v j)
  choose D hD using fun i => lift_coordinate ρ (L i)
  have zero (i) : ρ (a i) = 0 := by
    change χ.toLinearMap (Ideal.Quotient.mk (m^2) (a i)) = 0
    rw [ha i,van]
  refine ⟨⟨a,D,zero,fun i j => ?_,fun x hx H => ?_⟩⟩
  · rw [hD i _ (zero j),ha j,coord]
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact sep _ hx (fun i => (hD i x hx).symm.trans (H i))

end FanoThreefolds.PanelE.GenusSevenRecognition

end DifferentialFrame

section Orders

/-! The order filtration of the affine space of hyperplane readings. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

abbrev orderSpace (V : Submodule k R) (ρ : R →ₐ[k] k) (n : ℕ) : Submodule k R :=
  V ⊓ ((RingHom.ker ρ)^n : Ideal R).restrictScalars k

theorem mem_orderSpace (V : Submodule k R) (ρ : R →ₐ[k] k) (n : ℕ) (x : R) :
    x ∈ orderSpace V ρ n ↔ x ∈ V ∧ x ∈ RingHom.ker ρ^n := Iff.rfl

theorem orderSpace_le (V : Submodule k R) (ρ : R →ₐ[k] k) (n : ℕ) :
    orderSpace V ρ n ≤ V := inf_le_left

theorem orderSpace_anti (V : Submodule k R) (ρ : R →ₐ[k] k) {m n : ℕ} (h : m ≤ n) :
    orderSpace V ρ n ≤ orderSpace V ρ m :=
  fun _ hx => ⟨hx.1,Ideal.pow_le_pow_right h hx.2⟩

theorem finite_orderSpace (V : Submodule k R) [FiniteDimensional k V] (ρ : R →ₐ[k] k) (n : ℕ) :
    FiniteDimensional k (orderSpace V ρ n) :=
  Submodule.finiteDimensional_of_le (orderSpace_le V ρ n)

theorem order_bound (V : Submodule k R) [FiniteDimensional k V] (ρ : R →ₐ[k] k)
    (r d : ℕ) {B : Type*} [AddCommGroup B] [Module k B] (A : B →ₗ[k] R)
    (inc : LinearMap.range A ≤ V)
    (cov : ∀ z ∈ V, z ∈ RingHom.ker ρ ^ r → z ∈ LinearMap.range A)
    (high : (Module.finrank k (LinearMap.range A) : ℤ) ≤ (d : ℤ)) :
    Module.finrank k (orderSpace V ρ r) ≤ d := by
  letI : FiniteDimensional k (LinearMap.range A) := Submodule.finiteDimensional_of_le inc
  have sub : orderSpace V ρ r ≤ LinearMap.range A := fun z h => cov z h.1 h.2
  exact (Submodule.finrank_mono sub).trans (Int.ofNat_le.mp high)

/-- All numerical properties concern the given affine readings and the
actual square and powers of the maximal ideal at the chosen mark. -/
structure Orders (V : Submodule k R) (ρ : R →ₐ[k] k) : Prop where
  dim : Module.finrank k V = 9
  one : 1 ∈ V
  square : Module.finrank k (V * V) ≤ 35
  first : Module.finrank k (R ⧸ RingHom.ker ρ^2) = 4
  second : Module.finrank k (orderSpace V ρ 2) ≤ 5
  third : Module.finrank k (orderSpace V ρ 3) ≤ 1
  fourth : Module.finrank k (orderSpace V ρ 4) ≤ 0
  primitive : Primitive V
  varies : Polar.Varies V ρ

end FanoThreefolds.PanelE.GenusSevenRecognition

end Orders
